#!/usr/bin/env python3
"""Check that a LaTeX manuscript and optional check file obey the backward DAG.

Usage:
    python3 dag_check.py PAPER.tex [CHECKFILE.py]

Enforces the positional backward-only DAG and Supplement Firewall from
STANDARDS.md (Sec. 4 and Sec. 8):
  - Regions are identified by standard LaTeX markers:
      abstract    \\begin{abstract} ... \\end{abstract}
      intro       \\section[*][...]{Introduction} up to the next \\section
      main        after intro (or start) up to \\appendix / bibliography
      appendix    \\appendix (or \\begin{appendices}) up to the bibliography
      supplement  from the bibliography marker (\\bibliography{...},
                  \\printbibliography, or \\begin{thebibliography}) to EOF
  - Positional forward references are permitted only from front/abstract/intro
    (within pre-bibliography regions), from main text into a bound appendix,
    or to a float (table, figure, longtable) on the same side of the
    bibliography.
  - Supplement Firewall: nothing before the bibliography (including front
    matter, abstract, intro, main text, bound appendices, and pre-bibliography
    floats) may reference any label or check block in the supplement.
  - Duplicate \\label{...} definitions and common forward prose pointers
    ("shown below", "next section", "will be proved", etc.) outside front
    matter/abstract/intro are flagged as violations.
  - With an optional check file (verification/<paper>_check.py), uses Python's
    AST to extract every eq(label, line, ...) call site and verifies:
      (a) non-empty check suite, unique block IDs, literal (label, line)
          arguments, in-range source line numbers, valid paper labels with exact
          \\label{...} line match,
      (b) non-decreasing source line order across blocks,
      (c) every block carries a "# Derived from:" header, every paper label or
          check-only block ID cited on it is defined, respects the Supplement
          Firewall, and does not point forward (with the same main->appendix and
          same-side float exemptions as the paper check), and
      (d) the global "# Derived from:" dependency graph is strictly acyclic
          (including across main <-> appendix edges).

Exit status is 0 if no violation is found and 1 otherwise. Static linting is
necessary, not sufficient: manual review of global logical acyclicity, block
coverage, mutants, and prose supplement pointers remains mandatory.
"""
import argparse
import ast
import io
import re
import tokenize
import sys
from pathlib import Path

REF = re.compile(r"\\(?:eqref|ref|cref|Cref|autoref|pageref)\s*\*?\s*\{([^}]*)\}")
LABEL = re.compile(r"\\label\s*\{([^}]*)\}")
POINTER = re.compile(
    r"\b((?:see|shown|given|derived|discussed|treated|proved|defined|stated|"
    r"computed|described|explained|listed|analyzed|analysed|detailed|summarized|"
    r"presented|quantified|developed|introduced|returned to)\s+"
    r"(?:(?:in detail|separately)\s+)?"
    r"(?:below|later)|(?:next|following|subsequent|later)\s+"
    r"(?:section|subsection|appendix)|"
    r"will be (?:shown|derived|proved|discussed|treated|given|analyzed|analysed)|we will)\b",
    re.I,
)
INTRO_RE = re.compile(r"\\(?:section\s*\*?\s*(?:\[[^\]]*\]\s*)?|prlsec\s*)\{Introduction\b[^}]*\}")
SECTION_RE = re.compile(r"\\(?:section\s*\*?\s*(?:\[[^\]]*\]\s*)?|prlsec\s*)\{")
APPENDIX_RE = re.compile(r"\\appendix(?![A-Za-z@])|\\begin\s*\{appendices\}")
BIB_RE = re.compile(
    r"\\bibliography\s*\{|\\printbibliography(?![A-Za-z@])|\\begin\s*\{thebibliography\}"
)
FLOAT_RE = re.compile(
    r"\\begin\s*\{(table|figure|longtable)\*?\}.*?\\end\s*\{\1\*?\}", re.S
)


def strip_comments(text):
    """Mask standard verbatim material and comments while retaining source offsets."""
    tokens = re.compile(r"\\begin(?:[ \t\r\n]|%[^\n]*(?:\n|$))*\{(verbatim\*?)\}|\\verb(?![A-Za-z@])\*?|\\[^A-Za-z@\n]|%")
    inline = re.compile(r" *([^\n])[^\n]*?\1")
    eol = re.compile(r" *\r?\n")
    spans = []
    pos = 0
    while match := tokens.search(text, pos):
        pos = match.end()
        if match.group(1):
            closer = r"\end{" + match.group(1) + "}"
            end = text.find(closer, pos)
            pos = len(text) if end < 0 else end + len(closer)
        elif match.group() == "%":
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        elif match.group().startswith(r"\verb") and pos < len(text):
            line_end = eol.match(text, pos)
            if line_end:
                end = text.find("\n", line_end.end())
                pos = len(text) if end < 0 else end
            else:
                literal = inline.match(text, pos)
                if literal:
                    pos = literal.end()
                else:
                    end = text.find("\n", pos)
                    pos = len(text) if end < 0 else end
        elif match.group() != r"\\":
            continue
        spans.append((match.start(), pos))
    parts = []
    start = 0
    for left, right in spans:
        parts.extend((text[start:left], re.sub(r"[^\n]", " ", text[left:right])))
        start = right
    return "".join(parts) + text[start:]


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def regions(text):
    """Return a function mapping a character offset to its region name."""
    def find(rx, start=0):
        m = rx.search(text, start)
        return m.start() if m else None

    end = len(text)
    abs_a = find(re.compile(r"\\begin\s*\{abstract\}"))
    abs_b = find(re.compile(r"\\end\s*\{abstract\}"), abs_a + 1) if abs_a is not None else None
    intro = find(INTRO_RE)
    bib = find(BIB_RE)
    appendix = find(APPENDIX_RE)
    if bib is not None and appendix is not None and appendix > bib:
        # An \appendix inside the supplement does not create a bound appendix.
        appendix = None

    pre_bib_end = min(x for x in (appendix, bib, end) if x is not None)
    after_intro = None
    if intro is not None:
        nxt = find(SECTION_RE, intro + 1)
        if nxt is not None and nxt < pre_bib_end:
            after_intro = nxt
        else:
            after_intro = pre_bib_end

    bounds = []
    if abs_a is not None:
        bounds.append((abs_a, abs_b if abs_b is not None else end, "abstract"))
    if intro is not None:
        bounds.append((intro, after_intro, "intro"))
    main_start = after_intro if after_intro is not None else (abs_b if abs_b is not None else 0)
    if main_start < pre_bib_end:
        bounds.append((main_start, pre_bib_end, "main"))
    if appendix is not None:
        bounds.append((appendix, bib if bib is not None else end, "appendix"))
    if bib is not None:
        bounds.append((bib, end, "supplement"))

    def region(pos):
        for a, b, name in bounds:
            if a <= pos < b:
                return name
        return "front"

    return region


def float_spans(text):
    return [(m.start(), m.end()) for m in FLOAT_RE.finditer(text)]


def check_paper(path):
    text = strip_comments(Path(path).read_text(encoding="utf-8", errors="replace"))
    region = regions(text)
    floats = float_spans(text)
    labels = {}
    bad = []
    for m in LABEL.finditer(text):
        key = m.group(1).strip()
        if key in labels:
            first_ln = line_of(text, labels[key])
            dup_ln = line_of(text, m.start())
            bad.append((dup_ln, key, f"duplicate label (first defined at L{first_ln})"))
        else:
            labels[key] = m.start()

    n_refs = 0
    for m in REF.finditer(text):
        src = m.start()
        src_reg = region(src)
        for key in (k.strip() for k in m.group(1).split(",") if k.strip()):
            n_refs += 1
            if key not in labels:
                bad.append((line_of(text, src), key, "label not defined"))
                continue
            tgt = labels[key]
            tgt_reg = region(tgt)
            # Supplement firewall: nothing before bibliography may point into supplement.
            if src_reg != "supplement" and tgt_reg == "supplement":
                bad.append((
                    line_of(text, src),
                    key,
                    f"{src_reg} text points into the supplement (L{line_of(text, tgt)})",
                ))
                continue
            is_float = any(a <= tgt < b for a, b in floats)
            if tgt <= src or is_float or src_reg in ("abstract", "intro", "front"):
                continue
            if src_reg == "main" and tgt_reg == "appendix":
                continue
            bad.append((
                line_of(text, src),
                key,
                f"forward reference from {src_reg} to {tgt_reg} L{line_of(text, tgt)}",
            ))

    pointers = []
    for m in POINTER.finditer(text):
        if region(m.start()) in ("main", "appendix", "supplement"):
            ln = line_of(text, m.start())
            ctx = text[max(0, m.start() - 70):m.end() + 50].replace("\n", " ")
            pointers.append((ln, ctx))

    print(f"{path}: {len(labels)} labels, {n_refs} references checked")
    for ln, key, why in bad:
        print(f"  VIOLATION L{ln}: \\ref{{{key}}}: {why}")
    for ln, s in pointers:
        print(f"  VIOLATION L{ln}: prose pointer to later text: ...{s}...")
        bad.append((ln, "", "prose pointer"))
    return labels, text, bad


def extract_eq_calls(source_text, path):
    """Extract all eq(label, line, ...) call sites using Python's AST."""
    tree = ast.parse(source_text, filename=str(path))
    blocks = []
    errors = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        if not (isinstance(node.func, ast.Name) and node.func.id == "eq"):
            continue
        if len(node.args) < 2:
            errors.append(f"{path}:{node.lineno}: eq() call has fewer than 2 arguments")
            continue
        arg0, arg1 = node.args[0], node.args[1]
        if (
            isinstance(arg0, ast.Constant)
            and isinstance(arg0.value, str)
            and isinstance(arg1, ast.Constant)
            and isinstance(arg1.value, int)
            and not isinstance(arg1.value, bool)
        ):
            blocks.append((node.lineno, arg1.value, arg0.value))
        else:
            errors.append(
                f"{path}:{node.lineno}: eq() call requires literal (str, int) first two arguments"
            )
    blocks.sort(key=lambda item: item[0])
    return blocks, errors


def check_checkfile(path, labels, text, strict=False):
    raw = Path(path).read_text(encoding="utf-8", errors="replace")
    bad = []
    try:
        blocks, parse_errors = extract_eq_calls(raw, path)
    except SyntaxError as exc:
        bad.append(f"{path}:{exc.lineno or 0}: Python syntax error: {exc.msg}")
        print(f"{path}: 0 equation blocks checked (syntax error)")
        for b in bad:
            print("  VIOLATION " + b)
        return bad

    bad.extend(parse_errors)

    last_labeled = None
    for idx, (i1, t1, l1) in enumerate(blocks):
        if idx > 0:
            _, t0, l0 = blocks[idx - 1]
            if t1 < t0:
                bad.append(f"{path}:{i1}: block {l1} (L{t1}) comes after {l0} (L{t0})")
        if l1 in labels and line_of(text, labels[l1]) == t1:
            pos1 = labels[l1]
            if last_labeled is not None and last_labeled[0] == t1 and pos1 < last_labeled[2]:
                bad.append(f"{path}:{i1}: block {l1} (L{t1}) comes after {last_labeled[1]} (L{t1})")
            elif last_labeled is None or last_labeled[0] != t1 or pos1 > last_labeled[2]:
                last_labeled = (t1, l1, pos1)

    region = regions(text)
    floats = float_spans(text)
    line_start = [0] + [m.end() for m in re.finditer("\n", text)]
    n_tex_lines = len(line_start) - int(not text or text.endswith("\n"))
    in_float = lambda pos: any(a <= pos < b for a, b in floats)

    # Index both paper labels and check-only block IDs (e.g., chk:step_1).
    paper_prefixes = {k.split(":")[0] for k in labels if ":" in k}
    if not blocks:
        bad.append(f"{path}: no equation blocks")
    seen_ids = set()
    block_pos = {}
    block_order = {}
    for idx, (i, tex_line, label) in enumerate(blocks):
        block_order.setdefault(label, idx)
        if label in seen_ids:
            bad.append(f"{path}:{i}: duplicate block {label}")
        seen_ids.add(label)
        if label in labels:
            actual = line_of(text, labels[label])
            if actual != tex_line:
                bad.append(f"{path}:{i}: {label} is on L{actual}, not L{tex_line}")
        elif ":" in label and label.split(":")[0] in paper_prefixes:
            bad.append(f"{path}:{i}: unknown paper label {label}")
        if 1 <= tex_line <= n_tex_lines:
            block_pos.setdefault(label, (tex_line, line_start[tex_line - 1]))
        else:
            bad.append(
                f"{path}:{i}: block {label} line {tex_line} is out of range (1..{n_tex_lines})"
            )

    check_prefixes = {
        lbl.split(":")[0]
        for _, _, lbl in blocks
        if ":" in lbl and lbl not in labels
    }
    all_prefixes = sorted(paper_prefixes | check_prefixes)
    label_pat = (
        re.compile(
            r"(?<![A-Za-z0-9_])((?:"
            + "|".join(re.escape(p) for p in all_prefixes)
            + r"):[\w:.\-]+)"
        )
        if all_prefixes
        else None
    )

    arxiv_id_pat = None
    doi_start_pat = None
    ext_trail_pat = None
    doi_label_pat = None
    ext_nested_pat = re.compile(r"(?<![A-Za-z0-9])(?:arXiv|doi):", re.I)
    if strict:
        label_pat = re.compile(r"(?<![A-Za-z0-9_])([A-Za-z][\w-]*:[\w:.\-]+)")
        if all_prefixes:
            doi_label_pat = re.compile(
                r"(?<![A-Za-z0-9])(?:"
                + "|".join(re.escape(p) for p in all_prefixes)
                + r"):"
            )
        ext_trail_pat = re.compile(
            r"(?:$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:])|[.?!](?!$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:]))))|[.?!](?=$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:])))|:(?![\w:]))"
        )
        arxiv_id_pat = re.compile(
            r"(?<![\w:/.?!\)\]\}>])(?i:arXiv):(?:\d{4}\.\d{4,5}|[A-Za-z.-]+/\d{7})(?:[vV]\d+)?"
            r"(?=$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:])|[.?!](?!$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:]))))|[.?!](?=$|[\s,;]|[\])}'\"`>]+(?![\w\])}'\"`>\(\[\{<]|\x01|:(?=[\w:])))|:(?![\w:]))"
        )
        doi_start_pat = re.compile(r"(?<![\w:/.?!\)\]\}>])(?i:doi):10\.\d{4,9}/")

    def _strip_strict_ext_ids(text_payload):
        out = []
        pos = 0
        n = len(text_payload)
        while pos < n:
            m = doi_start_pat.search(text_payload, pos)
            if not m:
                out.append(text_payload[pos:])
                break
            out.append(text_payload[pos:m.start()])
            idx = m.end()
            j = idx
            depth = 0
            angle_depth = 0
            while j < n:
                ch = text_payload[j]
                if ch == "(":
                    depth += 1
                    j += 1
                elif ch == ")":
                    if depth == 0:
                        break
                    depth -= 1
                    j += 1
                elif ch == "<":
                    angle_depth += 1
                    j += 1
                elif ch == ">":
                    if angle_depth == 0:
                        break
                    angle_depth -= 1
                    j += 1
                elif ch in " \t\r\n,;[]{}'\"`?!":
                    break
                else:
                    j += 1
            if depth == 0 and angle_depth == 0:
                end = j
                while end > idx and text_payload[end - 1] in ".,;:":
                    end -= 1
                suffix = text_payload[idx:end]
                if (
                    suffix
                    and ext_trail_pat.match(text_payload, end)
                    and not ext_nested_pat.search(suffix)
                    and not (doi_label_pat is not None and doi_label_pat.search(suffix))
                ):
                    out.append("\x01")
                    pos = end
                    continue
            out.append(text_payload[m.start():idx])
            pos = idx
        return arxiv_id_pat.sub("\x01", "".join(out)).replace("\x01", " ")
    header_pattern = re.compile(r"(States|Test|Mutants?|Derived from|Labels used)(?:\s*\([^)]*\))?:")
    comment_rows = {
        tok.start[0]: re.sub(r"^(?:#\s*)+", "", tok.string)
        for tok in tokenize.generate_tokens(io.StringIO(raw).readline)
        if tok.type == tokenize.COMMENT and not tok.line[:tok.start[1]].strip()
    }
    def _has_nonempty_header_content(comments_list, j, h):
        raw_after = comments_list[j][h.end():].strip()
        if raw_after:
            content = re.sub(r"^(?:#\s*)+", "", raw_after)
        elif j + 1 < len(comments_list):
            content = comments_list[j + 1] or ""
        else:
            content = ""
        return bool(re.search(r"[A-Za-z0-9]", content)) and not header_pattern.match(content)
    deps = {}
    for k, (i, tex_line, label) in enumerate(blocks):
        if not (1 <= tex_line <= n_tex_lines):
            continue
        start = blocks[k - 1][0] if k else 0
        comments = [comment_rows.get(n) for n in range(start + 1, i + 1)]
        headers = [None if row is None else header_pattern.match(row) for row in comments]
        if not any(h and h[1] == "Derived from" for h in headers):
            bad.append(f"{path}:{i}: {label} has no '# Derived from:' header")
        for j, h in enumerate(headers):
            if h and h[1] == "Derived from":
                if not _has_nonempty_header_content(comments, j, h):
                    bad.append(f"{path}:{i}: {label} has empty '# Derived from:' header")
        if strict:
            for kind_label, kind_names in (("States", ("States",)), ("Test", ("Test",)), ("Mutants?", ("Mutant", "Mutants"))):
                if not any(
                    h and h[1] in kind_names and _has_nonempty_header_content(comments, j, h)
                    for j, h in enumerate(headers)
                ):
                    bad.append(f"{path}:{i}: {label} has no nonempty {kind_label} header")
        derived = []
        on = False
        for comment, h in zip(comments, headers):
            if h:
                on = h[1] == "Derived from"
            elif comment is None:
                on = False
            if on and label_pat is not None:
                payload = comment[h.end(1):h.end() - 1] + " " + comment[h.end():] if h else comment
                if strict:
                    payload = _strip_strict_ext_ids(payload)
                    if ext_nested_pat.search(payload):
                        bad.append(f"{path}:{i}: {label} has malformed external identifier")
                derived += label_pat.findall(payload)

        pos = labels.get(label, line_start[tex_line - 1])
        src_reg = region(pos)
        block_deps = deps.setdefault(label, [])
        for d in derived:
            d = d.rstrip(".:")
            if d == label:
                bad.append(f"{path}:{i}: self-dependency {label}")
                continue
            if d in labels:
                tgt_pos = labels[d]
                d_line = line_of(text, tgt_pos)
            elif d in block_pos:
                d_line, tgt_pos = block_pos[d]
            else:
                bad.append(f"{path}:{i}: {label} cites unknown label {d}")
                continue
            block_deps.append(d)

            tgt_reg = region(tgt_pos)
            if src_reg != "supplement" and tgt_reg == "supplement":
                bad.append(
                    f"{path}:{i}: {label} (L{tex_line}, {src_reg}) depends on supplement {d} (L{d_line})"
                )
                continue
            if (
                ((not strict) and in_float(pos) and label.startswith("tab:"))
                or in_float(tgt_pos)
                or (src_reg == "main" and tgt_reg == "appendix")
            ):
                continue
            later_on_line = False
            if d_line == tex_line:
                if label in labels and d in labels:
                    later_on_line = tgt_pos > pos
                elif d in block_order:
                    later_on_line = block_order[d] > k
            if d_line > tex_line or later_on_line:
                bad.append(
                    f"{path}:{i}: {label} (L{tex_line}) is derived from later {d} (L{d_line})"
                )

    if strict:
        missing_eqs = sorted(
            lbl for lbl in labels if lbl.startswith("eq:") and lbl not in seen_ids
        )
        for lbl in missing_eqs:
            bad.append(f"{path}: missing primary equation block for {lbl}")

    # Global cycle detection across all "# Derived from:" edges (including main <-> appendix).
    state = {}  # 0/absent=unvisited, 1=visiting, 2=done
    stack = []
    reported_cycles = set()

    def dfs(node):
        state[node] = 1
        stack.append(node)
        for nxt in deps.get(node, ()):
            st = state.get(nxt, 0)
            if st == 1:
                idx = stack.index(nxt)
                cyc = stack[idx:] + [nxt]
                key = tuple(sorted(cyc[:-1]))
                if key not in reported_cycles:
                    reported_cycles.add(key)
                    bad.append(f"{path}: derivation cycle detected: {' -> '.join(cyc)}")
            elif st == 0 and nxt in deps:
                dfs(nxt)
        stack.pop()
        state[node] = 2

    for node in deps:
        if state.get(node, 0) == 0:
            dfs(node)

    print(f"{path}: {len(blocks)} equation blocks checked for order and derivation sources")
    for b in bad:
        print("  VIOLATION " + b)
    return bad


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Verify backward-only DAG and Supplement Firewall for a LaTeX paper and optional check file."
    )
    parser.add_argument("paper", help="Path to the root .tex manuscript")
    parser.add_argument(
        "checkfile",
        nargs="?",
        help="Optional path to verification/<paper>_check.py",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Also require nonempty States/Test/Mutant headers and 100%% eq: label coverage.",
    )
    args = parser.parse_args(argv)
    labels, text, bad = check_paper(args.paper)
    if args.checkfile:
        bad = bad + check_checkfile(args.checkfile, labels, text, strict=args.strict)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

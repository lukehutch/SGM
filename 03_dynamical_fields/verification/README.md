[← Back to Paper III](../README.md) · [Repository Overview](../../README.md)

# Paper III — Reproducing All Verification Checks

Commands below are written to be run from this directory (`03_dynamical_fields/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`722 / 722` Checks)

Runs [`sgm_fields_check.py`](sgm_fields_check.py) (4,946 lines across all 115 numbered equation blocks of [`../sgm_fields.tex`](../sgm_fields.tex) in manuscript order, including mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 sgm_fields_check.py
```

---

## 2. Strict Backward-DAG & Equation-Order Audit

Enforces `--strict` 115-block manuscript-order equation alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper III editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py --strict ../sgm_fields.tex sgm_fields_check.py
python3 ../../common/verification/dag_check.py ../sgm_fields_medium.tex
python3 ../../common/verification/dag_check.py ../sgm_fields_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`SGMFields` + `SGMCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package (first-time Mathlib cache) and Paper III Lean 4 package
(cd ../../common/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper III and SGMCommon
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/SGM ../../common/lean/SGM

# Inspect kernel axioms for flagship Paper III theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p3_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import SGM.Fields
#print axioms SGM.Fields.bandwidth_balance_uniquely_fixes_einstein_tensor
#print axioms SGM.Fields.unwarped_planck_substrate_and_kugelblitz_floor
#print axioms SGM.Fields.radiative_trichotomy_branch0_and_branch1
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper III PDFs from Source

Builds `sgm_fields.tex` (substitute `sgm_fields_medium` or `sgm_fields_short` for the other editions) using the shared bibliography in [`../../bib/`](../../bib/):

```bash
mkdir -p /tmp/latex-build
BIB="$(realpath ../../bib)"
(
  cd ..
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_fields)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
)
```

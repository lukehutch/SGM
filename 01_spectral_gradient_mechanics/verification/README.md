[← Back to Paper I](../README.md) · [Repository Overview](../../README.md)

# Paper I — Reproducing All Verification Checks

Commands below are written to be run from this directory (`01_spectral_gradient_mechanics/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`1,015 / 1,015` Checks)

Runs [`sgm_check.py`](sgm_check.py) (6,501 lines across 203 blocks covering [`../sgm_full.tex`](../sgm_full.tex) and Supplements S1–S8 in manuscript order, including mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 sgm_check.py
```

---

## 2. Backward-DAG & Cross-Reference Audit

Checks all `\label`/`\ref` chains and acyclic ordering across all three Paper I editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py ../sgm_full.tex
python3 ../../common/verification/dag_check.py ../sgm_medium.tex
python3 ../../common/verification/dag_check.py ../sgm_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`SGMPaper1` + `SGMCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package (first-time Mathlib cache) and Paper I Lean 4 package
(cd ../../common/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper I and SGMCommon
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/SGM ../../common/lean/SGM

# Inspect kernel axioms for flagship Paper I theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p1_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import SGMPaper1
#print axioms SGM.Basic.no_grav_action_constant
#print axioms SGM.Basic.box_truncation_trace_distance
#print axioms SGM.Basic.route_I_force_frequency
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper I PDFs from Source

Builds `sgm_full.tex` (substitute `sgm_medium` or `sgm_short` for the other editions) using the shared bibliography in [`../../bib/`](../../bib/):

```bash
mkdir -p /tmp/latex-build
BIB="$(realpath ../../bib)"
(
  cd ..
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_full.tex
)
```

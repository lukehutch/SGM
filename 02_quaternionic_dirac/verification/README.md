[← Back to Paper II](../README.md) · [Repository Overview](../../README.md)

# Paper II — Reproducing All Verification Checks

Commands below are written to be run from this directory (`02_quaternionic_dirac/verification/`).

---

## 1. Symbolic/Numerical Suite (`1,680 / 1,680` Checks) & Spectral Testbench

Runs [`sgm_wavefn_check.py`](sgm_wavefn_check.py) (11,323 lines across 402 blocks covering [`../sgm_wavefn_full.tex`](../sgm_wavefn_full.tex) in manuscript order with mandatory negative-control mutants) and [`worked_example.py`](worked_example.py) (numerical Fourier-grid diagonalization testbench for Theorems 1, 2, and 4):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 sgm_wavefn_check.py
uv run --python 3.12 --with numpy --with scipy python3 worked_example.py
```

---

## 2. Backward-DAG & Cross-Reference Audit

Checks all `\label`/`\ref` chains and acyclic ordering across all three Paper II editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py ../sgm_wavefn_full.tex
python3 ../../common/verification/dag_check.py ../sgm_wavefn_medium.tex
python3 ../../common/verification/dag_check.py ../sgm_wavefn_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`SGMPaper2` + `SGMCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package (first-time Mathlib cache) and Paper II Lean 4 package
(cd ../../common/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper II and SGMCommon
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/SGM ../../common/lean/SGM

# Inspect kernel axioms for flagship Paper II theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p2_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import SGMPaper2
#print axioms SGM.Operators.riccati_exists_unique_fixed_point
#print axioms SGM.Operators.eriksen_block_decoupling
#print axioms SGM.Operators.unbounded_P_graph_contraction
#print axioms SGM.Semiclassical.thm_levels_crossed_one_to_one
#print axioms SGM.Semiclassical.thm_levels_monotone_one_to_one
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper II PDFs from Source

Builds `sgm_wavefn_full.tex` (substitute `sgm_wavefn_medium` or `sgm_wavefn_short` for the other editions) using the shared bibliography in [`../../bib/`](../../bib/):

```bash
mkdir -p /tmp/latex-build
BIB="$(realpath ../../bib)"
(
  cd ..
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_wavefn_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
)
```

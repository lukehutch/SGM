[← Back to Paper V](../README.md) · [Repository Overview](../../README.md)

# Paper V — Reproducing All Verification Checks

Commands below are written to be run from this directory (`05_particle_theory/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`586 / 586` Checks)

Runs [`sgm_particle_check.py`](sgm_particle_check.py) (6,447 lines across 70 equation blocks covering [`../sgm_particle.tex`](../sgm_particle.tex) in manuscript order, including CODATA 2022 / PDG 2024 / Storz Bell / NV Sorkin dataset audits and mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 sgm_particle_check.py
```

---

## 2. Backward-DAG & Equation-Order Audit

Checks 70-block manuscript-order equation alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper V editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py ../sgm_particle.tex sgm_particle_check.py
python3 ../../common/verification/dag_check.py ../sgm_particle_medium.tex
python3 ../../common/verification/dag_check.py ../sgm_particle_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`SGMParticle` + `SGMFields` + `SGMCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package, Paper III dependency, and Paper V Lean 4 package
(cd ../../common/lean && lake build)
(cd ../../03_dynamical_fields/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper V and its dependencies
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/SGM ../../03_dynamical_fields/lean/SGM ../../common/lean/SGM

# Inspect kernel axioms for flagship Paper V theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p5_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import SGM.Particle
#print axioms SGM.Particle.cl6_one_generation_16d_module
#print axioms SGM.Particle.stochastic_j3o_born_martingale_instrument
#print axioms SGM.Particle.koide_f4_deg_lt_6_slice_obstruction_and_cone_equiv
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper V PDFs from Source

Builds `sgm_particle.tex` (substitute `sgm_particle_medium` or `sgm_particle_short` for the other editions) using the shared bibliography in [`../../bib/`](../../bib/):

```bash
mkdir -p /tmp/latex-build
BIB="$(realpath ../../bib)"
(
  cd ..
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_particle.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_particle)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_particle.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_particle.tex
)
```

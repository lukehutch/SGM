[← Back to Common Infrastructure](../README.md) · [Repository Overview](../../README.md)

# Common Verification — Reproducing Repository-Wide Checks

Commands below are written to be run from this directory (`common/verification/`). For individual paper Python suites and paper-specific Lean builds, see each paper's `verification/README.md` ([Paper I](../../01_spectral_gradient_mechanics/verification/README.md) · [Paper II](../../02_quaternionic_dirac/verification/README.md) · [Paper III](../../03_dynamical_fields/verification/README.md) · [Paper IV](../../04_planck_to_hubble/verification/README.md) · [Paper V](../../05_particle_theory/verification/README.md)).

---

## 1. Repository-Wide Backward-DAG & Reference Audit (All 15 Editions)

Runs [`dag_check.py`](dag_check.py) across all 5 full manuscripts (with equation-block verification scripts where enforced) and all 10 medium/short editions:

```bash
python3 dag_check.py ../../01_spectral_gradient_mechanics/sgm_full.tex
python3 dag_check.py ../../02_quaternionic_dirac/sgm_wavefn_full.tex
python3 dag_check.py --strict ../../03_dynamical_fields/sgm_fields.tex ../../03_dynamical_fields/verification/sgm_fields_check.py
python3 dag_check.py --strict ../../04_planck_to_hubble/sgm_horizons.tex ../../04_planck_to_hubble/verification/sgm_horizons_check.py
python3 dag_check.py ../../05_particle_theory/sgm_particle.tex ../../05_particle_theory/verification/sgm_particle_check.py
for f in ../../0*_*/*_{medium,short}.tex; do
  python3 dag_check.py "$f"
done
```

---

## 2. Shared Lean 4 Library Build & Kernel Axiom Audit (`SGMCommon`)

Builds [`../lean/`](../lean/) (`SGMCommon`, 8 shared modules, 153 public theorems) and caches Mathlib4 once into `common/lean/.lake/packages` for reuse by all five per-paper packages:

```bash
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across SGMCommon
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/SGM

# Inspect kernel axioms for representative shared theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_common_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import SGMCommon
#print axioms SGM.Basic.no_grav_action_constant
#print axioms SGM.Algebra.Oct.oct_not_single_elem_closed
#print axioms SGM.Algebra.Oct.no_commuting_complex_structure
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 3. Citation Verification Record & Primary-Source Archives

- [`bib.md`](bib.md) (`14,086` lines): Full-text literature verification log auditing citations across Papers I–V directly against primary texts.
- [`source/`](source/): 32 archived primary-source arXiv/literature packages referenced across multiple papers.

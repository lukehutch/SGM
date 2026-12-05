[← Back to Repository Overview](../README.md)

# Common Verification & Lean 4 Infrastructure (`common/`)

Shared tooling, citation audits, primary-source literature archives, and foundational Lean 4 modules used by more than one paper across the five-paper series.

---

## 1. Shared Verification Assets (`common/verification/`)

| Path | Scope |
| :--- | :--- |
| [`verification/README.md`](verification/README.md) | Commands for running repository-wide DAG checks across all 15 `.tex` manuscripts and building/auditing the shared `SGMCommon` Lean 4 library. |
| [`verification/dag_check.py`](verification/dag_check.py) | 561-line automated backward-DAG, `\label`/`\ref`, manuscript-order equation alignment, and `--strict` coverage linter enforced across all 15 `.tex` manuscripts (`0` violations). |
| [`verification/bib.md`](verification/bib.md) | 14,086-line full-text citation verification record grounding references across Papers I–V directly against primary literature. |
| [`verification/source/`](verification/source/) | 32 archived primary-source arXiv/literature packages referenced across multiple papers. |

---

## 2. Shared Lean 4 Library (`common/lean/`, package `SGMCommon`)

Compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Holds the **8 foundational Lean 4 modules** (`1,963` leaf lines, **153** public theorems) shared across multiple papers, plus the single shared Mathlib4 cache at `common/lean/.lake/packages` (reused via `packagesDir = "../../common/lean/.lake/packages"` by all five per-paper Lean packages so Mathlib is downloaded and built once).

| Module | Lines | Proofs | Shared Across | Core Theorems Formalized |
| :--- | ---: | ---: | :--- | :--- |
| [`lean/SGM/Basic/Dimensions.lean`](lean/SGM/Basic/Dimensions.lean) | 138 | 11 pub | Papers I, III | `no_grav_action_constant`, `dimMatrix_det` ($`\det = 2`$), `dimMatrix_mul_inv`, `planck_force_cancel_hbar`, `hbar_cancels_grav_force`, `radians_per_crossing_scale_invariant` |
| [`lean/SGM/Algebra/QuaternionSpinor.lean`](lean/SGM/Algebra/QuaternionSpinor.lean) | 179 | 25 pub | Papers I, II, III, V | `e1_sq`..`e1_mul_e3`, `vector_quaternion_product`, `quatToSpinor_spinorToQuat`, `sigma1_eq_quat`..`neg_i_sigma3_eq_left_e3`, `spinQuat_matches_pauli`, `spinQuat_right_phase_invariant`, `spinQuat_left_rotor` |
| [`lean/SGM/Algebra/BimoduleOctonions.lean`](lean/SGM/Algebra/BimoduleOctonions.lean) | 482 | 79 pub | Papers II, V | `quat_bimodule_commutator`, `linearMap_jacobi`, `single_elem_closure_iff_assoc`, Fano `Oct` (`normSq_mul`, `left_alternative`, `right_alternative`, `commutant_collapse`, `no_commuting_complex_structure`, `oct_element_jacobi_failure`, `oct_clifford_anticomm`, `d7_real_symbol_elliptic`), `bimoduleFlow_ode`, `bimoduleFlow_norm_blowup` |
| [`lean/SGM/Algebra/WeylUniqueness.lean`](lean/SGM/Algebra/WeylUniqueness.lean) | 124 | 6 pub | Papers II, V | `twoSidedOp_linearIndependent` (16-element basis), `scalar_op_uniqueness`, `majoranaConj`, `majoranaConj_sq`, `majoranaConj_anticomm_e3`, `majoranaConj_comm_left`, `majoranaConj_normSq` |
| [`lean/SGM/Differential/MaxwellBiquat.lean`](lean/SGM/Differential/MaxwellBiquat.lean) | 170 | 6 pub | Papers I, II | `div_curl_zero`, `faraday_from_potentials`, `charge_conservation_from_maxwell`, `rs_vector_energy_density`, `optical_maxwell_factorization`, `congruence_symmetric` |
| [`lean/SGM/Differential/CurvedKinematics.lean`](lean/SGM/Differential/CurvedKinematics.lean) | 393 | 13 pub | Papers I, II | `schwarzschild_strong_field_triad`, `isotropic_schwarzschild_proper_accel`, `general_static_slice_proper_accel_norm`, `equivalence_principle_freefall`, `grav_pair_counting_3`, `bmv_entanglement_purity`, `sn_two_site_orthogonalization`, `eih_sandwich_symmetric`, `radiative_meanfield_gw_power_bias`, `bekenstein_bh_saturation`, `horizon_zitter_and_tolman_gap` |
| [`lean/SGM/Operators/WeightedHilbert.lean`](lean/SGM/Operators/WeightedHilbert.lean) | 147 | 5 pub | Papers I, II | `weighted_norm_equiv_integral`, `lapse_rescaling_isometry`, `weighted_to_unweighted_symmetric`, `ehrenfest_commutator_derivative`, `sgm_ehrenfest_force_law` |
| [`lean/SGM/Operators/CInverseSeries.lean`](lean/SGM/Operators/CInverseSeries.lean) | 330 | 8 pub | Papers II, III | `riccatiQ_contraction`, `W_binomial_ball_bound`, `cauchy_truncation_remainder`, `lapse_kinetic_identity`, `dressed_square_first_order`, `lorentz_scalar_dressing_split`, `geodetic_ppn_coefficient`, `app_a6_shift_counterexample` |

All five per-paper Lean packages (`01_spectral_gradient_mechanics/lean`, `02_quaternionic_dirac/lean`, `03_dynamical_fields/lean`, `04_planck_to_hubble/lean`, `05_particle_theory/lean`) depend on `SGMCommon` via `path = "../../common/lean"` (with Papers IV and V also depending on Paper III's `SGMFields` via `path = "../../03_dynamical_fields/lean"`).

---

## Reproducing Shared Checks

For commands to run repository-wide DAG linting across all 15 manuscripts and build/axiom-audit `SGMCommon`, see **[`verification/README.md`](verification/README.md)**.

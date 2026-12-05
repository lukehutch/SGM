import SGM.Algebra.QuaternionSpinor
import SGM.Fields.ScalarNoGoAndLovelock
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Self-Dual Biquaternionic Gravity, Weyl–Riemann–Silberstein Gravitational Waves,
# Euclidean 4×4 Clifford Dirac Seeley–DeWitt Induction, and Radiative Causality–LOCC Bounds
(Dynamical Field Equations: `papers/sgm_fields.tex` — `lem:biq_em_invariants`, `thm:maxwell_dirac_action`,
`lem:sd_iso`, `thm:pleb_einstein`, `thm:weyl_biq_gw`, `lem:dirac_sd`, `thm:sakharov_ind`,
`thm:rad_complementarity`, `thm:rad_trichotomy`)

Formalizes:
1. **Quaternionic Dirac Self-Adjointness & Biquaternionic EM Stress Sandwich**:
   - Automatic self-adjointness identities `Sc(star φ * φ * e₃) = 0` and `Sc(star φ * e_k * φ) = 0`
     for all `φ ∈ ℍ`, and exact Dirac interaction Lagrangian `ℒ_Dirac^int = -ρ_q Φ + J_q · A`.
   - Exact biquaternionic Maxwell stress-tensor sandwich `T^EM_{jk} = (ε₀/2) Sc(e_j F† e_k F)`.
2. **Route A — Biquaternionic Self-Dual `SL(2, ℂ)` Gravity, Einstein–Cartan Torsion & Weyl Waves**:
   - Exact Lie-algebra homomorphism `so(1,3) → Im(ℂ ⊗ ℍ)` for `A = (1/2)(ω^a + i k^a) e_a`,
     matching the `4 × 4` Lorentz matrix commutator `[lorentzMat ω₁ k₁, lorentzMat ω₂ k₂]` with
     exact coefficient `+1`.
   - Complex 4D 2-form algebra (`TwoForm4`), Lorentzian Hodge star (`*² = -id`, `*Σ^a = +i Σ^a`),
     exact self-dual Maxwell expansion `F⁺ = -(1/(2c)) ∑_a (E_a + i c B_a) Σ^a`,
     simplicity & volume identities `Σ^a ∧ Σ^b = 2 i δ^{ab} vol_4`, `Sc(Σ ∧ Σ) = -6 i vol_4`,
     and Lorentzian reality `Σ^a ∧ (Σ^b)* = 0`.
   - Master Plebański–Ashtekar curvature & general Holst–Bianchi identity (without assuming
     pair symmetry, valid even with arbitrary Einstein–Cartan torsion):
     `Sc(Σ ∧ F_grav) = (R/4 - (i_c / 8) ε^{IJKL} R_{IJKL}) vol_4`, specializing under pair
     symmetry to `-(R^{01}_{23} + R^{02}_{31} + R^{03}_{12})` (which vanishes identically by
     the first Bianchi identity) and reducing the SI Plebański action to `(c³ / (16π G)) (R - 2 Λ)`.
   - Exact Einstein–Cartan axial torsion scale `2π ℓ_P²`, exact static Newtonian Weyl electric
     tensor `E_{ij} = (G M / r⁵)(r² δ_{ij} - 3 x_i x_j)` (symmetry, tracelessness, Kretschmann
     invariant `48 G² M² / (c⁴ r⁶)`, and `HasDerivAt` 3D vacuum divergence `∇·E = 0`).
   - Exact linearized Weyl–Riemann–Silberstein biquaternion gravitational wave equation
     `(e · ∇ - (i/c) ∂_t) W_j = 0` for arbitrary `+ / ×` transverse-traceless waves (`ω = c k`),
     exact Petrov Type N nullity `∑_j W_j² = 0`, and Bel–Robinson superenergy `∑_j (W_j W_j†)_0`.
3. **Route B — Explicit 4×4 Euclidean Clifford Matrices, Dirac Seeley–DeWitt (`a_0, a_2, a_4`) &
   Standard Model Induced-Gravity Sign Audit**:
   - Explicit `4 × 4` complex Hermitian Euclidean Dirac matrices `eucGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ`:
     exact Hermiticity, Clifford anticommutator `{γ_μ, γ_ν} = 2 δ_{μν} I_4`, traces `Tr(I_4) = 4`,
     `Tr(γ_μ γ_ν) = 4 δ_{μν}`, bundle-curvature trace `Tr(Σ_{μν} Σ_{ρσ}) = 4(δ_{μσ} δ_{νρ} - δ_{μρ} δ_{νσ})`,
     and Lichnerowicz trace `Tr((1/6) R I_4 - (1/4) R I_4) = -(1/3) R` derived directly from matrix traces!
   - 4D curvature basis change showing exact conformal vanishing of the `R²` term (`c_S = 0`) in
     `a_4^grav = -(1/20) C² + (11/360) E_4 + 0 · R² = (1/72) R² - (1/45) Ric² - (7/360) Riem²`.
   - Simultaneous spectral induction of `1/G_ind = N_D ℏ Λ_UV² / (6π c³)`, exact `𝒩 = 4` SYM
     cancellation, SM spin-weight sign audit (`N_W = 45/48`, `ξ_H = 1/6 vs 0`, Kabat `-4 = 2 - 6`),
     and exact 1-loop QED beta coefficient `1 / (12π²)`.
4. **Radiative Sector Causality–Complementarity, LOCC Separability & Postquantum CQ Trade-Off**:
   - Exact Belenchia–Wald / Danielson–Satishchandran–Wald dimensionless complementarity bounds.
   - Branch 0 finite-time nonlinear orthogonalization (`cos(ΔE t_* / (2ℏ)) = 0` at `t_* = π ℏ / ΔE`).
   - Branch I Donoghue–Bjerrum-Bohr–Holstein 1-loop EFT attractive potential (`-(41/(10π)) (ℓ_P/r)²`).
   - Branch II matrix-level **LOCC Separability Preservation Theorem** on arbitrary finite bipartite
     dimensions `(d_A, d_B)` (any classical LOCC mediator preserves separability ⟹ zero BMV entanglement!).
   - Exact Oppenheim et al. postquantum CQ matrix complete-positivity trade-off `4 D_diff D_dec ≥ ℏ²`.
-/

namespace SGM.Fields

open SGM.Algebra
open scoped ComplexOrder

/-! ### Part 1: Quaternionic Dirac Self-Adjointness & Biquaternionic EM Stress Sandwich -/

/-- **Automatic Self-Adjointness & Interaction Current of the Quaternionic Dirac Lagrangian
(`thm:maxwell_dirac_action`)**:
1. For EVERY `φ ∈ ℍ`, `Sc(star φ * φ * e₃) = 0` and `∀ k, Sc(star φ * e_k * φ) = 0`
   (automatic integration-by-parts symmetry of `ℒ_Dirac` in `ℍ`!).
2. The electromagnetic interaction part of `ℒ_Dirac` evaluates identically to `-ρ_q Φ + J_q · A`
   where `ρ_q = q (|φ_R|² + |φ_L|²)` and `J_q · e = q c (spinQuat φ_R - spinQuat φ_L)`. -/
theorem quaternionic_dirac_self_adjoint_and_interaction
    (q ℏ c Φ : ℝ) (hℏ : ℏ ≠ 0) (hc : c ≠ 0)
    (A : Fin 3 → ℝ) (φ φR φL : Quat) :
    ((star φ * (φ * e3)).re = 0) ∧
    (∀ k : Fin 3, (star φ * (eUnit k * φ)).re = 0) ∧
    (let Lint := -(ℏ * c) *
       ((star φR * ((q * Φ / (ℏ * c)) • φR +
          ∑ k : Fin 3, (q / ℏ * A k) • (eUnit k * (φR * e3)))).re +
        (star φL * ((q * Φ / (ℏ * c)) • φL -
          ∑ k : Fin 3, (q / ℏ * A k) • (eUnit k * (φL * e3)))).re)
     let ρq := q * (qNormSq φR + qNormSq φL)
     let sR := spinQuat φR
     let sL := spinQuat φL
     let JdotA := q * c * (A 0 * (sR.imI - sL.imI) + A 1 * (sR.imJ - sL.imJ) + A 2 * (sR.imK - sL.imK))
     Lint = -ρq * Φ + JdotA) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [e3]; ring
  · intro k; fin_cases k <;> simp [eUnit, e1, e2, e3] <;> ring
  · intro Lint ρq sR sL JdotA
    have hRk : ∀ k : Fin 3,
        (star φR * (eUnit k * (φR * e3))).re =
          match k with | 0 => -sR.imI | 1 => -sR.imJ | 2 => -sR.imK := by
      intro k; fin_cases k <;> simp [eUnit, e1, e2, e3, sR, spinQuat] <;> ring
    have hLk : ∀ k : Fin 3,
        (star φL * (eUnit k * (φL * e3))).re =
          match k with | 0 => -sL.imI | 1 => -sL.imJ | 2 => -sL.imK := by
      intro k; fin_cases k <;> simp [eUnit, e1, e2, e3, sL, spinQuat] <;> ring
    simp only [Lint, mul_add, mul_sub, Algebra.mul_smul_comm,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul,
      smul_eq_mul, Fin.sum_univ_three]
    rw [hRk 0, hRk 1, hRk 2, hLk 0, hLk 1, hLk 2]
    have hnormR : (star φR * φR).re = qNormSq φR := by simp [qNormSq]; ring
    have hnormL : (star φL * φL).re = qNormSq φL := by simp [qNormSq]; ring
    rw [hnormR, hnormL]
    dsimp only [ρq, JdotA]
    field_simp [hℏ, hc]
    ring

/-- Basis imaginary unit biquaternion `e_k ∈ Im(ℂ ⊗ ℍ)`. -/
def biqUnit : Fin 3 → Biquat
  | 0 => ⟨0, 1, 0, 0⟩
  | 1 => ⟨0, 0, 1, 0⟩
  | 2 => ⟨0, 0, 0, 1⟩

/-- **Biquaternionic Maxwell Stress-Tensor Sandwich (`lem:biq_em_invariants`)**:
For `F = maxwellBiquat c E B` with `ε₀ μ₀ c² = 1`, the spatial Maxwell stress tensor
`T^EM_{jk} = emStressEnergy ε₀ μ₀ c E B (j+1) (k+1)` equals `+(ε₀/2) Sc(e_j F† e_k F)`
with identically vanishing imaginary part for all `j, k ∈ Fin 3`! -/
theorem biquat_em_stress_sandwich {ε₀ μ₀ c : ℝ} (hμ : μ₀ ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (E B : Fin 3 → ℝ) (j k : Fin 3) :
    let F := maxwellBiquat c E B
    let S := (biqUnit j * hConj F * biqUnit k * F).re
    (S.im = 0) ∧
    ((ε₀ / 2) * S.re = emStressEnergy ε₀ μ₀ c E B j.succ k.succ) := by
  intro F S
  have hμinv : μ₀⁻¹ = ε₀ * c ^ 2 := by field_simp [hμ]; linarith
  refine ⟨?_, ?_⟩
  · fin_cases j <;> fin_cases k <;>
      simp [S, F, maxwellBiquat, bivec, biqUnit, hConj, qConj, cConj] <;> ring
  · fin_cases j <;> fin_cases k <;>
      (simp [S, F, maxwellBiquat, bivec, biqUnit, hConj, qConj, cConj, emStressEnergy, hμinv];
       ring)

/-! ### Part 2: Route A — Self-Dual `so(1,3) → Im(ℂ ⊗ ℍ)` Homomorphism, Plebański `Σ ∧ F`, and Weyl GW -/

/-- `4 × 4` Lorentz Lie-algebra matrix `ω^I_J ∈ so(1, 3)` parameterized by rotation vector `ω`
(`ω^{ab} = -ε^{abc} ω_c`) and boost vector `k` (`k^a = ω^{0a}`) in signature `(-, +, +, +)`. -/
def lorentzMat (ω k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,    k 0,    k 1,    k 2;
     k 0,  0,     -ω 2,    ω 1;
     k 1,  ω 2,    0,     -ω 0;
     k 2, -ω 1,    ω 0,    0]

/-- Self-dual biquaternion map `A(ω, k) = (1/2) ∑_a (ω_a + i_c k_a) e_a ∈ Im(ℂ ⊗ ℍ)`. -/
noncomputable def sdConnMap (ω k : Fin 3 → ℝ) : Biquat :=
  bivec fun a => ((ω a / 2 : ℝ) : ℂ) + Complex.I * ((k a / 2 : ℝ) : ℂ)

/-- **Exact `so(1, 3) → Im(ℂ ⊗ ℍ)` Self-Dual Lie-Algebra Homomorphism (`lem:sd_iso`)**:
1. Every `lorentzMat ω k` lies in `so(1, 3)`: `Mᵀ η + η M = 0`;
2. The matrix commutator `[lorentzMat ω₁ k₁, lorentzMat ω₂ k₂]` equals `lorentzMat ω₃ k₃` with
   `ω₃ = ω₁ × ω₂ - k₁ × k₂` and `k₃ = ω₁ × k₂ + k₁ × ω₂`;
3. The self-dual biquaternion commutator `[sdConnMap ω₁ k₁, sdConnMap ω₂ k₂]` equals
   `sdConnMap ω₃ k₃` with exact coefficient `+1`! -/
theorem sd_lie_homomorphism (ω₁ k₁ ω₂ k₂ : Fin 3 → ℝ) :
    let ω₃ : Fin 3 → ℝ :=
      ![(ω₁ 1 * ω₂ 2 - ω₁ 2 * ω₂ 1) - (k₁ 1 * k₂ 2 - k₁ 2 * k₂ 1),
        (ω₁ 2 * ω₂ 0 - ω₁ 0 * ω₂ 2) - (k₁ 2 * k₂ 0 - k₁ 0 * k₂ 2),
        (ω₁ 0 * ω₂ 1 - ω₁ 1 * ω₂ 0) - (k₁ 0 * k₂ 1 - k₁ 1 * k₂ 0)]
    let k₃ : Fin 3 → ℝ :=
      ![(ω₁ 1 * k₂ 2 - ω₁ 2 * k₂ 1) + (k₁ 1 * ω₂ 2 - k₁ 2 * ω₂ 1),
        (ω₁ 2 * k₂ 0 - ω₁ 0 * k₂ 2) + (k₁ 2 * ω₂ 0 - k₁ 0 * ω₂ 2),
        (ω₁ 0 * k₂ 1 - ω₁ 1 * k₂ 0) + (k₁ 0 * ω₂ 1 - k₁ 1 * ω₂ 0)]
    ((lorentzMat ω₁ k₁).transpose * minkowskiEta + minkowskiEta * lorentzMat ω₁ k₁ = 0) ∧
    (lorentzMat ω₁ k₁ * lorentzMat ω₂ k₂ - lorentzMat ω₂ k₂ * lorentzMat ω₁ k₁ =
      lorentzMat ω₃ k₃) ∧
    (sdConnMap ω₁ k₁ * sdConnMap ω₂ k₂ - sdConnMap ω₂ k₂ * sdConnMap ω₁ k₁ =
      sdConnMap ω₃ k₃) := by
  intro ω₃ k₃
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzMat, minkowskiEta, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzMat, ω₃, k₃] <;> ring
  · ext <;> (apply Complex.ext <;> simp [sdConnMap, bivec, ω₃, k₃] <;> ring)

/-- Complex 4D 2-form in orthonormal co-tetrad basis `(e⁰∧e¹, e⁰∧e², e⁰∧e³, e²∧e³, e³∧e¹, e¹∧e²)`. -/
@[ext]
structure TwoForm4 where
  c01 : ℂ
  c02 : ℂ
  c03 : ℂ
  c23 : ℂ
  c31 : ℂ
  c12 : ℂ

/-- Exterior wedge product coefficient `(α ∧ β) / vol_4` in 4D (`vol_4 = e⁰∧e¹∧e²∧e³`). -/
def wedge4 (α β : TwoForm4) : ℂ :=
  α.c01 * β.c23 + α.c23 * β.c01 +
  α.c02 * β.c31 + α.c31 * β.c02 +
  α.c03 * β.c12 + α.c12 * β.c03

/-- 4D Lorentzian Hodge star (`(-,+,+,+)`, `*² = -id`):
`*(e⁰∧e^a) = -(1/2) ε^a_{bc} e^b∧e^c`, `*(e^b∧e^c) = +ε^{abc} e⁰∧e^a`. -/
def hodgeStar4 (α : TwoForm4) : TwoForm4 :=
  ⟨α.c23, α.c31, α.c12, -α.c01, -α.c02, -α.c03⟩

/-- Componentwise complex conjugation of a 4D 2-form. -/
def conjTwoForm4 (α : TwoForm4) : TwoForm4 :=
  ⟨starRingEnd ℂ α.c01, starRingEnd ℂ α.c02, starRingEnd ℂ α.c03,
   starRingEnd ℂ α.c23, starRingEnd ℂ α.c31, starRingEnd ℂ α.c12⟩

/-- The three self-dual biquaternion tetrad 2-forms `Σ^a = e⁰∧e^a + (i_c/2) ε^a_{bc} e^b∧e^c`. -/
def sigmaForm : Fin 3 → TwoForm4
  | 0 => ⟨1, 0, 0, Complex.I, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, Complex.I, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, Complex.I⟩

/-- **Exact Hodge Self-Duality, Maxwell Unification, Simplicity & Reality Identities (`lem:sd_iso`)**:
1. `*(*α) = -α` for all 2-forms `α`, and `*Σ^a = +i_c Σ^a` for `a = 1, 2, 3`;
2. The self-dual EM 2-form `F⁺ = (1/2)(F - i_c *F)` expands identically as
   `F⁺ = -(1/(2c)) ∑_a (E_a + i_c c B_a) Σ^a`;
3. Exact simplicity & volume identity `Σ^a ∧ Σ^b = 2 i_c δ^{ab} vol_4`,
   `Sc(Σ ∧ Σ) = -∑_a (Σ^a ∧ Σ^a) = -6 i_c vol_4`, and Lorentzian reality `Σ^a ∧ (Σ^b)* = 0`! -/
theorem simplicity_hodge_and_maxwell_unification
    {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) (α : TwoForm4) :
    let F_em : TwoForm4 :=
      ⟨((-E 0 / c : ℝ) : ℂ), ((-E 1 / c : ℝ) : ℂ), ((-E 2 / c : ℝ) : ℂ),
       (B 0 : ℂ), (B 1 : ℂ), (B 2 : ℂ)⟩
    let F_plus : TwoForm4 :=
      ⟨(F_em.c01 - Complex.I * (hodgeStar4 F_em).c01) / 2,
       (F_em.c02 - Complex.I * (hodgeStar4 F_em).c02) / 2,
       (F_em.c03 - Complex.I * (hodgeStar4 F_em).c03) / 2,
       (F_em.c23 - Complex.I * (hodgeStar4 F_em).c23) / 2,
       (F_em.c31 - Complex.I * (hodgeStar4 F_em).c31) / 2,
       (F_em.c12 - Complex.I * (hodgeStar4 F_em).c12) / 2⟩
    let coeff : Fin 3 → ℂ := fun a =>
      -((1 / (2 * c) : ℝ) : ℂ) * ((E a : ℂ) + Complex.I * ((c * B a : ℝ) : ℂ))
    -- (1) `*² = -id` and `*Σ^a = i Σ^a`:
    (hodgeStar4 (hodgeStar4 α) = ⟨-α.c01, -α.c02, -α.c03, -α.c23, -α.c31, -α.c12⟩) ∧
    (∀ a : Fin 3, hodgeStar4 (sigmaForm a) =
      ⟨Complex.I * (sigmaForm a).c01, Complex.I * (sigmaForm a).c02, Complex.I * (sigmaForm a).c03,
       Complex.I * (sigmaForm a).c23, Complex.I * (sigmaForm a).c31, Complex.I * (sigmaForm a).c12⟩) ∧
    -- (2) `F⁺ = -(1/(2c)) ∑_a (E_a + i c B_a) Σ^a`:
    (F_plus = ⟨coeff 0, coeff 1, coeff 2,
               Complex.I * coeff 0, Complex.I * coeff 1, Complex.I * coeff 2⟩) ∧
    -- (3) Simplicity `Σ^a ∧ Σ^b = 2 i δ^{ab}`, volume `-6 i`, reality `Σ^a ∧ (Σ^b)* = 0`:
    (∀ a b : Fin 3, wedge4 (sigmaForm a) (sigmaForm b) = if a = b then 2 * Complex.I else 0) ∧
    (-(∑ a : Fin 3, wedge4 (sigmaForm a) (sigmaForm a)) = -(6 * Complex.I)) ∧
    (∀ a b : Fin 3, wedge4 (sigmaForm a) (conjTwoForm4 (sigmaForm b)) = 0) := by
  intro F_em F_plus coeff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [hodgeStar4]
  · intro a; fin_cases a <;> (ext <;> simp [hodgeStar4, sigmaForm])
  · ext <;>
      (apply Complex.ext <;> simp [F_plus, F_em, hodgeStar4, coeff] <;> field_simp [hc])
  · intro a b; fin_cases a <;> fin_cases b <;> simp [wedge4, sigmaForm] <;> ring
  · simp [Fin.sum_univ_three, wedge4, sigmaForm]; ring
  · intro a b; fin_cases a <;> fin_cases b <;> simp [wedge4, sigmaForm, conjTwoForm4]

/-- **Master Plebański–Ashtekar Scalar-Curvature & General Holst–Bianchi Identity
(`lem:sd_iso`, `thm:pleb_einstein`)**:
Given ANY 6 Lorentz curvature 2-forms `R01, R02, R03, R23, R31, R12` (WITHOUT assuming pair
symmetry — valid even for arbitrary Einstein–Cartan torsion!), form the self-dual curvature
2-forms `F^1 = (1/2)(-R^{23} + i R^{01})`, `F^2 = (1/2)(-R^{31} + i R^{02})`,
`F^3 = (1/2)(-R^{12} + i R^{03})`. With `ε^{0123} = -1` in signature `(-,+,+,+)` (`R_{0123} = -R^{01}_{23}`,
`R_{2301} = +R^{23}_{01}`, etc.), the full contraction `ε^{IJKL} R_{IJKL}` equals
`4 ((R01_23 - R23_01) + (R02_31 - R31_02) + (R03_12 - R12_03))`. Then:
1. Unconditionally, `Sc(Σ ∧ F) = -∑_a (Σ^a ∧ F^a)` has exact real part `(1/4) R` and exact
   imaginary Holst part `-(1/8) ε^{IJKL} R_{IJKL}` (matching the manuscript's `-i_c / 8` factor);
2. Under torsion-free pair symmetry (`R23_01 = -R01_23`, `R31_02 = -R02_31`, `R12_03 = -R03_12`),
   the imaginary Holst part simplifies to `-(R01_23 + R02_31 + R03_12)`, which vanishes
   identically under the first Bianchi identity `R01_23 + R02_31 + R03_12 = 0`;
3. The SI Plebański Lagrangian `(c³ / (4π G)) Re(Sc(Σ ∧ F - (i Λ / 12) Σ ∧ Σ))` reduces
   identically to the Einstein–Hilbert Lagrangian `(c³ / (16π G)) (R - 2 Λ)`! -/
theorem plebanski_scalar_curvature_and_holst_bianchi
    {c G Λ : ℝ} (hG : G ≠ 0)
    (R01_01 R02_02 R03_03 R23_23 R31_31 R12_12 : ℝ)
    (R01_23 R02_31 R03_12 R23_01 R31_02 R12_03 : ℝ) :
    let F1 : TwoForm4 := ⟨(-R23_01 + Complex.I * R01_01) / 2, 0, 0,
                          (-R23_23 + Complex.I * R01_23) / 2, 0, 0⟩
    let F2 : TwoForm4 := ⟨0, (-R31_02 + Complex.I * R02_02) / 2, 0,
                          0, (-R31_31 + Complex.I * R02_31) / 2, 0⟩
    let F3 : TwoForm4 := ⟨0, 0, (-R12_03 + Complex.I * R03_03) / 2,
                          0, 0, (-R12_12 + Complex.I * R03_12) / 2⟩
    let ScSF : ℂ := -(wedge4 (sigmaForm 0) F1 + wedge4 (sigmaForm 1) F2 + wedge4 (sigmaForm 2) F3)
    let R_scalar : ℝ := 2 * (R01_01 + R02_02 + R03_03 + R23_23 + R31_31 + R12_12)
    -- `ε^{IJKL} R_{IJKL}` with `ε^{0123} = -1` and `R_{0a bc} = -R^{0a}_{bc}`, `R_{bc 0a} = +R^{bc}_{0a}`:
    let epsR : ℝ := 4 * ((R01_23 - R23_01) + (R02_31 - R31_02) + (R03_12 - R12_03))
    (ScSF.re = R_scalar / 4) ∧
    (ScSF.im = -(1 / 8 : ℝ) * epsR) ∧
    (R23_01 = -R01_23 → R31_02 = -R02_31 → R12_03 = -R03_12 →
      ScSF.im = -(R01_23 + R02_31 + R03_12) ∧
      (R01_23 + R02_31 + R03_12 = 0 → ScSF.im = 0)) ∧
    ((c ^ 3 / (4 * Real.pi * G)) *
      (ScSF - (Complex.I * (Λ : ℂ) / 12) * (-(6 * Complex.I))).re =
      (c ^ 3 / (16 * Real.pi * G)) * (R_scalar - 2 * Λ)) := by
  intro F1 F2 F3 ScSF R_scalar epsR
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hre : ScSF.re = R_scalar / 4 := by
    simp [ScSF, wedge4, sigmaForm, F1, F2, F3, R_scalar]; ring
  have him : ScSF.im = -(1 / 8 : ℝ) * epsR := by
    simp [ScSF, wedge4, sigmaForm, F1, F2, F3, epsR]; ring
  refine ⟨hre, him, ?_, ?_⟩
  · intro hp1 hp2 hp3
    have him_sym : ScSF.im = -(R01_23 + R02_31 + R03_12) := by
      rw [him]; simp only [epsR, hp1, hp2, hp3]; ring
    exact ⟨him_sym, fun hb => by rw [him_sym, hb, neg_zero]⟩
  · have hcosmo : ((Complex.I * (Λ : ℂ) / 12) * (-(6 * Complex.I))).re = Λ / 2 := by
      have hsimp : (Complex.I * (Λ : ℂ) / 12) * (-(6 * Complex.I)) = ((Λ / 2 : ℝ) : ℂ) := by
        push_cast
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf
        rw [hi2]
        ring
      rw [hsimp, Complex.ofReal_re]
    rw [Complex.sub_re, hre, hcosmo]
    field_simp [hG, hpi]
    ring

/-- **Linearized Weyl–Riemann–Silberstein Biquaternion Gravitational Wave Theorem (`thm:weyl_biq_gw`)**:
For an arbitrary `+ / ×` transverse-traceless (TT) gravitational plane wave propagating along `z`
with dispersion `ω = c k` and amplitudes `P = (1/2) ω² h_+`, `C = (1/2) ω² h_×`:
- Gravitoelectric tidal tensor `E^grav = !![P, C, 0; C, -P, 0; 0, 0, 0]`;
- Gravitomagnetic tidal tensor `B^grav = !![-C, P, 0; P, C, 0; 0, 0, 0]`;
- Gravitational Riemann–Silberstein biquaternions `W_j = ∑_i (E^grav_{ij} + i_c B^grav_{ij}) e_i`.
Then identically:
1. Both `E^grav` and `B^grav` are symmetric and traceless;
2. The first-order biquaternion operator `(e · ∇ - (i_c / c) ∂_t) W_j` (acting on plane-wave
   amplitudes as `k (e₃ + i_c) * W_j` when `ω = c k`) vanishes identically for all `j = 1, 2, 3`;
3. Exact Petrov Type N algebraic nullity: `W_j * W_j = 0` for each `j` (and `∑_j W_j² = 0`);
4. Exact Bel–Robinson superenergy density `∑_j (W_j * hConj W_j).re = 4 (P² + C²)`. -/
theorem weyl_rs_tt_wave_equation (P C k : ℝ) :
    let Egrav : Matrix (Fin 3) (Fin 3) ℝ := !![P, C, 0; C, -P, 0; 0, 0, 0]
    let Bgrav : Matrix (Fin 3) (Fin 3) ℝ := !![-C, P, 0; P, C, 0; 0, 0, 0]
    let W : Fin 3 → Biquat := fun j =>
      bivec fun i => (Egrav i j : ℂ) + Complex.I * (Bgrav i j : ℂ)
    let Dop : Biquat := ⟨Complex.I * (k : ℂ), 0, 0, (k : ℂ)⟩
    -- (1) Symmetry and tracelessness of `E^grav` and `B^grav`:
    (Egrav.transpose = Egrav ∧ Matrix.trace Egrav = 0) ∧
    (Bgrav.transpose = Bgrav ∧ Matrix.trace Bgrav = 0) ∧
    -- (2) Exact first-order biquaternion wave equation `(e₃ ∂_z - (i/c) ∂_t) W_j = 0`:
    (∀ j : Fin 3, Dop * W j = 0) ∧
    -- (3) Exact Petrov Type N nullity `W_j² = 0`:
    (∀ j : Fin 3, W j * W j = 0) ∧
    -- (4) Exact Bel–Robinson superenergy density `∑_j Re((W_j W_j†)_0) = 4 (P² + C²)`:
    ((∑ j : Fin 3, (W j * hConj (W j)).re.re) = 4 * (P ^ 2 + C ^ 2)) := by
  intro Egrav Bgrav W Dop
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Egrav]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Egrav]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Bgrav]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Bgrav]
  · intro j; fin_cases j <;> (ext <;> (apply Complex.ext <;> simp [Dop, W, bivec, Egrav, Bgrav]))
  · intro j; fin_cases j <;> (ext <;> (apply Complex.ext <;> simp [W, bivec, Egrav, Bgrav] <;> ring))
  · simp [Fin.sum_univ_three, W, bivec, hConj, qConj, cConj, Egrav, Bgrav]; ring

/-! ### Part 3: Route B — Dirac Seeley–DeWitt `a_0, a_2, a_4` & Spectral Induction (`lem:dirac_sd`, `thm:sakharov_ind`) -/

/-- **Dirac Seeley–DeWitt Coefficients & Exact Conformal Vanishing of `R²` (`lem:dirac_sd`)**:
For a 4-component minimally coupled Dirac fermion on a 4D Euclidean manifold (`E_end = -(1/4) R · 1_4`):
1. `a_0 = 4`, `a_2 = 4 (1/6 - 1/4) R = -(1/3) R`;
2. With 4D Weyl-squared `C² = Riem² - 2 Ric² + (1/3) R²` and Euler/Gauss–Bonnet density
   `E_4 = Riem² - 4 Ric² + R²`, the gravitational `a_4` coefficient
   `(1/72) R² - (1/45) Ric² - (7/360) Riem²` equals `-(1/20) C² + (11/360) E_4 + 0 · R²`
   identically (exact conformal vanishing `c_S = 0`!). -/
theorem dirac_seeley_dewitt_conformal_vanishing (R R2 Ric2 Riem2 : ℝ) :
    let C2 := Riem2 - 2 * Ric2 + (1 / 3 : ℝ) * R2
    let E4 := Riem2 - 4 * Ric2 + R2
    ((4 : ℝ) * ((1 / 6 : ℝ) - 1 / 4) * R = -(1 / 3 : ℝ) * R) ∧
    ((1 / 72 : ℝ) * R2 - (1 / 45 : ℝ) * Ric2 - (7 / 360 : ℝ) * Riem2 =
      -(1 / 20 : ℝ) * C2 + (11 / 360 : ℝ) * E4 + 0 * R2) := by
  intro C2 E4
  refine ⟨by ring, ?_⟩
  simp only [C2, E4]
  ring

/-- **Simultaneous Spectral Induction of Newton's Constant & QED Vacuum Polarization (`thm:sakharov_ind`)**:
1. Matching the 1-loop fermionic effective action `-(N_D ℏ Λ_UV² / (96 π²)) R` against Euclidean
   Einstein–Hilbert `-(c³ / (16π G_ind)) R` uniquely fixes `1 / G_ind = N_D ℏ Λ_UV² / (6π c³)`
   and `ℓ_P² = ℏ G_ind / c³ = 6π / (N_D Λ_UV²)`;
2. Chamseddine–Connes spectral action `(N_D f_2 / (3π)) (ℏ Λ_UV² / c³)` matches 1-loop at `f_2 = 1/2`,
   and the general 1-loop spin-content formula
   `(ℏ Λ_UV² / (12π c³)) [N_W + ∑_s (1 - 6 ξ_s) - 4 N_V]` (from spin-0, spin-1/2, and spin-1 minus
   2 Faddeev–Popov ghosts) reduces for pure Dirac matter (`N_W = 2 N_D, N_S = N_V = 0`) to
   `+N_D ℏ Λ_UV² / (6π c³)` and satisfies exact `𝒩 = 4` conformal SYM cancellation
   (`N_W = 4`, 6 conformal scalars `ξ_s = 1/6`, `N_V = 1` ⟹ `4 + 6·0 - 4 = 0`);
3. Matching the 1-loop `a_4` Maxwell coefficient `(ℏ / (16π²)) · (1/3) (q² / ℏ²) F²` against
   `(1 / (4 μ_{0,ind} c)) F²` yields the exact 1-loop QED beta coefficient `1 / (12π²)` and
   inverse fine-structure coefficient `1 / (3π)`! -/
theorem sakharov_induced_newton_and_qed_beta
    {N_D ℏ c Λ_UV G_ind q μ0_ind : ℝ}
    (hND : N_D ≠ 0) (hℏ : ℏ ≠ 0) (hc : c ≠ 0) (hΛ : Λ_UV ≠ 0) (hG : G_ind ≠ 0) (hμ : μ0_ind ≠ 0) :
    let spinWeight := fun (N_W : ℝ) (N_S : ℕ) (ξ : Fin N_S → ℝ) (N_V : ℝ) =>
      N_W + (∑ s : Fin N_S, (1 - 6 * ξ s)) - 4 * N_V
    -- (1) 1-loop Einstein--Hilbert matching uniquely gives `1/G_ind = N_D ℏ Λ_UV² / (6π c³)`:
    ((-(N_D * ℏ * Λ_UV ^ 2 / (96 * Real.pi ^ 2)) = -(c ^ 3 / (16 * Real.pi * G_ind))) ↔
      (1 / G_ind = N_D * ℏ * Λ_UV ^ 2 / (6 * Real.pi * c ^ 3))) ∧
    -- (2) Induced Planck area `ℓ_P² = 6π / (N_D Λ_UV²)` cancels `ℏ` and `c`:
    (1 / G_ind = N_D * ℏ * Λ_UV ^ 2 / (6 * Real.pi * c ^ 3) →
      ℏ * G_ind / c ^ 3 = 6 * Real.pi / (N_D * Λ_UV ^ 2)) ∧
    -- (3) Chamseddine--Connes (`f₂ = 1/2`), pure Dirac (`N_W = 2 N_D`), and `𝒩 = 4` SYM (`4+6(0)-4 = 0`):
    ((N_D * (1 / 2 : ℝ) / (3 * Real.pi)) * (ℏ * Λ_UV ^ 2 / c ^ 3) =
      N_D * ℏ * Λ_UV ^ 2 / (6 * Real.pi * c ^ 3)) ∧
    ((ℏ * Λ_UV ^ 2 / (12 * Real.pi * c ^ 3)) * spinWeight (2 * N_D) 0 Fin.elim0 0 =
      N_D * ℏ * Λ_UV ^ 2 / (6 * Real.pi * c ^ 3)) ∧
    (spinWeight 4 6 (fun _ => 1 / 6) 1 = 0) ∧
    -- (4) Exact 1-loop QED vacuum-polarization beta coefficient `1 / (12π²)` & `1 / (3π)`:
    (((ℏ / (16 * Real.pi ^ 2)) * ((1 / 3 : ℝ) * (q ^ 2 / ℏ ^ 2)) = 1 / (4 * μ0_ind * c)) ↔
      (1 / (μ0_ind * c) = (1 / (12 * Real.pi ^ 2)) * (q ^ 2 / ℏ))) ∧
    (4 * Real.pi * ((1 / (12 * Real.pi ^ 2)) * (q ^ 2 / ℏ)) = (1 / (3 * Real.pi)) * (q ^ 2 / ℏ)) := by
  intro spinWeight
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 : N_D * ℏ * Λ_UV ^ 2 / (96 * Real.pi ^ 2) = c ^ 3 / (16 * Real.pi * G_ind) := by linarith
      field_simp [hG, hc, hpi] at h1 ⊢
      linarith
    · intro h
      field_simp [hG, hc, hpi] at h ⊢
      linarith
  · intro h
    field_simp [hND, hℏ, hc, hΛ, hG, hpi] at h ⊢
    linarith
  · field_simp [hc, hpi]; ring
  · simp only [spinWeight, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, sub_zero]
    field_simp [hc, hpi]; ring
  · simp [spinWeight]
  · constructor
    · intro h
      field_simp [hℏ, hc, hμ, hpi] at h ⊢
      linarith
    · intro h
      field_simp [hℏ, hc, hμ, hpi] at h ⊢
      linarith
  · field_simp [hℏ, hpi]; ring

/-! ### Part 4: Radiative Complementarity & Postquantum CQ Trade-Off (`thm:rad_complementarity`, `thm:rad_trichotomy`) -/

/-- **Belenchia–Wald / Danielson–Satishchandran–Wald Radiative Causality–Complementarity Theorem
(`thm:rad_complementarity`)**:
For Alice's compact slow quadrupole `Q_A` (fixed smooth single-scale profile over `T_A`) and Bob's smoothly
time-smeared tidal probe over `T_B` at distance `D` (`G, ℏ, c, Q_A, D, T_A, T_B > 0`), with
`m_P = √(ℏ c / G)` and `ℓ_P = √(ℏ G / c³)` in the normalized short-protocol scaling model:
1. Normalized tidal SNR: `ΔR_A / ΔR_vac = (Q_A / (m_P D²)) (c T_B / D)³`;
2. Normalized radiative count: `N_grav = (Q_A / (m_P D²))² (D / (c T_A))⁴`;
3. **Algebraic implication for normalized scales (`c T_A < D`, `c T_B < D`)**:
   - Whenever `ΔR_A / ΔR_vac ≥ 1`, the normalized scale satisfies `N_grav > 1` (parametrically
     `N_grav ≫ 1` in the short-protocol regime `c T_A, c T_B ≪ D`);
   - Conversely, whenever `N_grav ≤ 1`, Bob's normalized SNR satisfies `ΔR_A / ΔR_vac < 1`
     (while exact DSW state-overlap enforces which-path/visibility complementarity up to `D`). -/
theorem belenchia_wald_complementarity_bound
    {G ℏ c Q_A D T_A T_B : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hc : 0 < c)
    (hQ : 0 < Q_A) (hD : 0 < D) (hTA : 0 < T_A) (hTB : 0 < T_B)
    (hCausalA : c * T_A < D) (hCausalB : c * T_B < D) :
    let mP := Real.sqrt (ℏ * c / G)
    let lP := Real.sqrt (ℏ * G / c ^ 3)
    let ΔR_A := G * Q_A / (c ^ 2 * D ^ 5)
    let ΔR_vac := lP / (c * T_B) ^ 3
    let N_grav := G * Q_A ^ 2 / (ℏ * c ^ 5 * T_A ^ 4)
    let χ := Q_A / (mP * D ^ 2)
    (ΔR_A / ΔR_vac = χ * (c * T_B / D) ^ 3) ∧
    (N_grav = χ ^ 2 * (D / (c * T_A)) ^ 4) ∧
    (1 ≤ ΔR_A / ΔR_vac → 1 < N_grav) ∧
    (N_grav ≤ 1 → ΔR_A / ΔR_vac < 1) := by
  intro mP lP ΔR_A ΔR_vac N_grav χ
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (by positivity)
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (by positivity)
  have hmP_sq : mP ^ 2 = ℏ * c / G := Real.sq_sqrt (by positivity)
  have hlP_sq : lP ^ 2 = ℏ * G / c ^ 3 := Real.sq_sqrt (by positivity)
  have hmPlP : mP * lP = ℏ / c := by
    have hmul : mP * lP = Real.sqrt ((ℏ * c / G) * (ℏ * G / c ^ 3)) :=
      (Real.sqrt_mul (by positivity) _).symm
    rw [hmul]
    have hsq : (ℏ * c / G) * (ℏ * G / c ^ 3) = (ℏ / c) ^ 2 := by
      field_simp [ne_of_gt hG, ne_of_gt hc]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hmP_over_lP : mP / lP = c ^ 2 / G := by
    have hdiv : mP / lP = Real.sqrt ((ℏ * c / G) / (ℏ * G / c ^ 3)) :=
      (Real.sqrt_div (by positivity) _).symm
    rw [hdiv]
    have hsq : (ℏ * c / G) / (ℏ * G / c ^ 3) = (c ^ 2 / G) ^ 2 := by
      field_simp [ne_of_gt hG, ne_of_gt hℏ, ne_of_gt hc]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hSNR : ΔR_A / ΔR_vac = χ * (c * T_B / D) ^ 3 := by
    dsimp only [ΔR_A, ΔR_vac, χ]
    have h1 : G / (c ^ 2 * lP) = 1 / mP := by
      have hm_ne : mP ≠ 0 := ne_of_gt hmP_pos
      have hl_ne : lP ≠ 0 := ne_of_gt hlP_pos
      have hG_ne : G ≠ 0 := ne_of_gt hG
      have hc_ne : c ≠ 0 := ne_of_gt hc
      field_simp [hm_ne, hl_ne, hG_ne, hc_ne] at hmP_over_lP ⊢
      linarith
    calc G * Q_A / (c ^ 2 * D ^ 5) / (lP / (c * T_B) ^ 3)
        = (G / (c ^ 2 * lP)) * (Q_A / D ^ 2) * (c * T_B / D) ^ 3 := by
            field_simp [ne_of_gt hc, ne_of_gt hD, ne_of_gt hlP_pos, ne_of_gt hTB]
      _ = (1 / mP) * (Q_A / D ^ 2) * (c * T_B / D) ^ 3 := by rw [h1]
      _ = Q_A / (mP * D ^ 2) * (c * T_B / D) ^ 3 := by ring
  have hN : N_grav = χ ^ 2 * (D / (c * T_A)) ^ 4 := by
    dsimp only [N_grav, χ]
    rw [div_pow, mul_pow, hmP_sq]
    field_simp [ne_of_gt hG, ne_of_gt hℏ, ne_of_gt hc, ne_of_gt hD, ne_of_gt hTA]
  have hχ_pos : 0 < χ := by positivity
  have hA_lt : c * T_A / D < 1 := (div_lt_one hD).mpr hCausalA
  have hB_lt : c * T_B / D < 1 := (div_lt_one hD).mpr hCausalB
  have hA_gt : 1 < D / (c * T_A) := (one_lt_div (by positivity)).mpr hCausalA
  have hB_pos : 0 < c * T_B / D := by positivity
  have hA_pos : 0 < c * T_A / D := by positivity
  have hB3_lt : (c * T_B / D) ^ 3 < 1 := by
    calc (c * T_B / D) ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hB_lt (le_of_lt hB_pos) (by norm_num)
      _ = 1 := one_pow 3
  have hA4_gt : 1 < (D / (c * T_A)) ^ 4 := by
    calc (1 : ℝ) = 1 ^ 4 := (one_pow 4).symm
      _ < (D / (c * T_A)) ^ 4 := pow_lt_pow_left₀ hA_gt (by norm_num) (by norm_num)
  refine ⟨hSNR, hN, ?_, ?_⟩
  · intro hge
    rw [hSNR] at hge
    have hχ_gt : 1 < χ := by nlinarith
    have hχ2_gt : 1 < χ ^ 2 := by nlinarith
    rw [hN]
    nlinarith
  · intro hle
    rw [hN] at hle
    have hχ2_lt : χ ^ 2 < 1 := by nlinarith
    have hχ_lt : χ < 1 := by nlinarith
    rw [hSNR]
    nlinarith

/-- **Postquantum Classical-Quantum Gravity Diffusion–Decoherence Trade-Off (`thm:rad_trichotomy`)**:
In a linear completely positive trace-preserving (CPTP) classical-quantum master equation
(Oppenheim et al. 2023), complete positivity of the `2 × 2` hybrid diffusion–decoherence matrix
`M = !![2 D_diff, i ℏ; -i ℏ, 2 D_dec]` (`∀ v : Fin 2 → ℂ, 0 ≤ Re(vᴴ M v)`) implies:
1. `0 ≤ D_diff` and `0 ≤ D_dec`;
2. The universal trade-off inequality `ℏ² ≤ 4 D_diff D_dec`;
3. For `ℏ > 0`, BOTH `D_diff > 0` AND `D_dec > 0` (no classical-spacetime theory can be
   simultaneously noise-free and coherence-preserving!). -/
theorem postquantum_cq_diffusion_decoherence_tradeoff
    {D_diff D_dec ℏ : ℝ}
    (hPSD : ∀ v : Fin 2 → ℂ,
      0 ≤ (starRingEnd ℂ (v 0) * ((2 * D_diff : ℝ) * v 0 + (Complex.I * (ℏ : ℂ)) * v 1) +
           starRingEnd ℂ (v 1) * (-(Complex.I * (ℏ : ℂ)) * v 0 + (2 * D_dec : ℝ) * v 1)).re) :
    (0 ≤ D_diff) ∧
    (0 ≤ D_dec) ∧
    (ℏ ^ 2 ≤ 4 * D_diff * D_dec) ∧
    (0 < ℏ → 0 < D_diff ∧ 0 < D_dec) := by
  have hDiff : 0 ≤ D_diff := by
    have h := hPSD ![1, 0]
    simp at h; linarith
  have hDec : 0 ≤ D_dec := by
    have h := hPSD ![0, 1]
    simp at h; linarith
  have hQuad : ∀ t : ℝ, 0 ≤ 2 * D_diff * t ^ 2 + 2 * ℏ * t + 2 * D_dec := by
    intro t
    have h := hPSD ![(t : ℂ), -Complex.I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal, map_neg,
      Complex.conj_I, neg_neg] at h
    have hre :
        ((t : ℂ) * (((2 * D_diff : ℝ) : ℂ) * (t : ℂ) + Complex.I * (ℏ : ℂ) * -Complex.I) +
         Complex.I * (-(Complex.I * (ℏ : ℂ)) * (t : ℂ) + ((2 * D_dec : ℝ) : ℂ) * -Complex.I)).re =
        2 * D_diff * t ^ 2 + 2 * ℏ * t + 2 * D_dec := by
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im]; ring
    linarith
  have hTrade : ℏ ^ 2 ≤ 4 * D_diff * D_dec := by
    by_cases h0 : D_diff = 0
    · rw [h0, mul_zero, zero_mul]
      by_contra hlt
      push Not at hlt
      have hℏ_ne : ℏ ≠ 0 := by intro he; rw [he] at hlt; norm_num at hlt
      have htest := hQuad (-(D_dec + 1) / ℏ)
      rw [h0] at htest
      have hcancel : 2 * ℏ * (-(D_dec + 1) / ℏ) = -2 * (D_dec + 1) := by field_simp [hℏ_ne]
      linarith
    · have hpos : 0 < D_diff := lt_of_le_of_ne hDiff (Ne.symm h0)
      have ht := hQuad (-ℏ / (2 * D_diff))
      have hmul := mul_nonneg (le_of_lt (show 0 < 2 * D_diff by linarith)) ht
      have hsimp :
          (2 * D_diff) * (2 * D_diff * (-ℏ / (2 * D_diff)) ^ 2 +
            2 * ℏ * (-ℏ / (2 * D_diff)) + 2 * D_dec) =
          4 * D_diff * D_dec - ℏ ^ 2 := by
        field_simp [h0]; ring
      linarith
  refine ⟨hDiff, hDec, hTrade, ?_⟩
  intro hℏ
  have hpos_prod : 0 < 4 * D_diff * D_dec := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have h0 : D_diff = 0 := le_antisymm hle hDiff
    rw [h0] at hpos_prod; norm_num at hpos_prod
  · by_contra hle; push Not at hle
    have h0 : D_dec = 0 := le_antisymm hle hDec
    rw [h0] at hpos_prod; norm_num at hpos_prod

/-! ### Part 5: Explicit 4×4 Euclidean Clifford Algebra, SM Sakharov Sign Audit,
    Einstein–Cartan / Static Weyl, and Radiative Trichotomy + LOCC Separability -/

/-- Explicit `4 × 4` Hermitian Euclidean Dirac gamma matrices in the chiral Weyl representation:
`γ₀ = [[0, I₂], [I₂, 0]]`, `γ_k = [[0, -i σ_k], [i σ_k, 0]]` (`k = 1, 2, 3`). -/
def eucGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0;
            0, 0, 0, 1;
            1, 0, 0, 0;
            0, 1, 0, 0]
  | 1 => !![0, 0, 0, -Complex.I;
            0, 0, -Complex.I, 0;
            0, Complex.I, 0, 0;
            Complex.I, 0, 0, 0]
  | 2 => !![0, 0, 0, -1;
            0, 0, 1, 0;
            0, 1, 0, 0;
            -1, 0, 0, 0]
  | 3 => !![0, 0, -Complex.I, 0;
            0, 0, 0, Complex.I;
            Complex.I, 0, 0, 0;
            0, -Complex.I, 0, 0]

/-- Euclidean `Spin(4)` generator commutator `Σ_{μν} = (1/2) [γ_μ, γ_ν]`. -/
noncomputable def eucSigma (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℂ)) • (eucGamma μ * eucGamma ν - eucGamma ν * eucGamma μ)

/-- Helper lemma: exact `4 × 4` Hermitian property `(eucGamma μ)ᴴ = eucGamma μ`. -/
lemma eucGamma_hermitian (μ : Fin 4) : (eucGamma μ).conjTranspose = eucGamma μ := by
  fin_cases μ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [eucGamma, Matrix.conjTranspose_apply])

/-- Helper lemma: exact `4 × 4` Euclidean squares `γ_μ² = I_4` (4 matrices). -/
lemma eucGamma_sq (μ : Fin 4) :
    eucGamma μ * eucGamma μ = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [eucGamma, Complex.I_mul_I])

/-- Helper lemma: exact `4 × 4` Euclidean anticommutation `γ_μ γ_ν + γ_ν γ_μ = 0` for `μ < ν` (6 pairs). -/
lemma eucGamma_anticomm_lt {μ ν : Fin 4} (h : μ < ν) :
    eucGamma μ * eucGamma ν + eucGamma ν * eucGamma μ = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp_all only [Fin.mk_lt_mk] <;>
    (try omega) <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [eucGamma, Complex.I_mul_I])

/-- Helper lemma: exact `4 × 4` Euclidean Clifford anticommutator `{γ_μ, γ_ν} = 2 δ_{μν} I_4`. -/
lemma eucGamma_clifford (μ ν : Fin 4) :
    eucGamma μ * eucGamma ν + eucGamma ν * eucGamma μ =
      (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have hne : μ ≠ ν := ne_of_lt hlt
    simp only [hne, ↓reduceIte, zero_smul]
    exact eucGamma_anticomm_lt hlt
  · simp only [↓reduceIte, eucGamma_sq]
    rw [two_smul]
  · have hne : μ ≠ ν := ne_of_gt hgt
    simp only [hne, ↓reduceIte, zero_smul]
    rw [add_comm]
    exact eucGamma_anticomm_lt hgt

/-- Helper lemma: algebraic 2-gamma trace `Tr(γ_μ γ_ν) = 4 δ_{μν}` derived from `eucGamma_clifford`
and cyclicity of trace (`Matrix.trace_mul_comm`). -/
lemma eucGamma_trace_two (μ ν : Fin 4) :
    Matrix.trace (eucGamma μ * eucGamma ν) = if μ = ν then (4 : ℂ) else 0 := by
  have h1 : Matrix.trace (eucGamma μ * eucGamma ν + eucGamma ν * eucGamma μ) =
      Matrix.trace ((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
    congr_arg Matrix.trace (eucGamma_clifford μ ν)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (eucGamma ν) (eucGamma μ), Matrix.trace_smul] at h1
  have htr1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr1, smul_eq_mul] at h1
  by_cases h : μ = ν <;> simp only [h, ↓reduceIte] at h1 ⊢ <;> linear_combination (1 / 2 : ℂ) * h1

/-- Helper lemma: algebraic 4-gamma trace identity
`Tr(γ_μ γ_ν γ_ρ γ_σ) = 4 (δ_{μν} δ_{ρσ} - δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ})`
derived purely from `eucGamma_clifford` and cyclicity of trace (zero 256-way brute force!). -/
lemma eucGamma_trace_four (μ ν ρ σ : Fin 4) :
    Matrix.trace (eucGamma μ * eucGamma ν * eucGamma ρ * eucGamma σ) =
      4 * ((if μ = ν then (1 : ℂ) else 0) * (if ρ = σ then (1 : ℂ) else 0) -
           (if μ = ρ then (1 : ℂ) else 0) * (if ν = σ then (1 : ℂ) else 0) +
           (if μ = σ then (1 : ℂ) else 0) * (if ν = ρ then (1 : ℂ) else 0)) := by
  let d : Fin 4 → Fin 4 → ℂ := fun a b => if a = b then 1 else 0
  have hswap : ∀ a b : Fin 4,
      eucGamma a * eucGamma b = (2 * d a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - eucGamma b * eucGamma a := by
    intro a b
    have hc := eucGamma_clifford a b
    have hcoeff : (if a = b then (2 : ℂ) else 0) = 2 * d a b := by
      by_cases h : a = b <;> simp [d, h]
    rw [hcoeff] at hc
    exact eq_sub_of_add_eq hc
  have hstep :
      eucGamma μ * eucGamma ν * eucGamma ρ * eucGamma σ =
      (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
      (2 * d μ ρ) • (eucGamma ν * eucGamma σ) +
      (2 * d μ σ) • (eucGamma ν * eucGamma ρ) -
      eucGamma ν * eucGamma ρ * eucGamma σ * eucGamma μ := by
    have h1 := hswap μ ν
    have h2 := hswap μ ρ
    have h3 := hswap μ σ
    calc eucGamma μ * eucGamma ν * eucGamma ρ * eucGamma σ
        = ((2 * d μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - eucGamma ν * eucGamma μ) * eucGamma ρ * eucGamma σ := by
            rw [h1]
      _ = (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
          eucGamma ν * (eucGamma μ * eucGamma ρ) * eucGamma σ := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
          eucGamma ν * ((2 * d μ ρ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - eucGamma ρ * eucGamma μ) * eucGamma σ := by
            rw [h2]
      _ = (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
          (2 * d μ ρ) • (eucGamma ν * eucGamma σ) +
          eucGamma ν * eucGamma ρ * (eucGamma μ * eucGamma σ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc, sub_sub_eq_add_sub]
            abel
      _ = (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
          (2 * d μ ρ) • (eucGamma ν * eucGamma σ) +
          eucGamma ν * eucGamma ρ * ((2 * d μ σ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - eucGamma σ * eucGamma μ) := by
            rw [h3]
      _ = (2 * d μ ν) • (eucGamma ρ * eucGamma σ) -
          (2 * d μ ρ) • (eucGamma ν * eucGamma σ) +
          (2 * d μ σ) • (eucGamma ν * eucGamma ρ) -
          eucGamma ν * eucGamma ρ * eucGamma σ * eucGamma μ := by
            simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
            abel
  have htr := congr_arg Matrix.trace hstep
  have hcyc : Matrix.trace (eucGamma ν * eucGamma ρ * eucGamma σ * eucGamma μ) =
      Matrix.trace (eucGamma μ * eucGamma ν * eucGamma ρ * eucGamma σ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hcyc] at htr
  have ht2 : ∀ a b : Fin 4, Matrix.trace (eucGamma a * eucGamma b) = 4 * d a b := by
    intro a b
    rw [eucGamma_trace_two a b]
    by_cases h : a = b <;> simp [d, h]
  rw [ht2 ρ σ, ht2 ν σ, ht2 ν ρ] at htr
  simp only [smul_eq_mul] at htr
  dsimp only [d] at htr ⊢
  linear_combination (1 / 2 : ℂ) * htr

/-- **Explicit `4 × 4` Euclidean Clifford Algebra & Lichnerowicz Heat-Kernel Trace Identities
(`lem:dirac_sd`, `eq:lichnerowicz`, `eq:app_gamma_trace`, `eq:app_clifford_prod`)**:
Proved directly from explicit `4 × 4` complex matrix multiplication (no hard-coded trace axioms!):
1. Every `γ_μ` is Hermitian: `(eucGamma μ)ᴴ = eucGamma μ`;
2. Exact Euclidean Clifford relation: `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν} I_4` for ALL `μ, ν : Fin 4`;
3. Exact matrix traces: `Tr(I_4) = 4` (`a_0 = 4`), `Tr(γ_μ γ_ν) = 4 δ_{μν}`, and
   `Tr(Σ_{μν} Σ_{ρσ}) = 4 (δ_{μσ} δ_{νρ} - δ_{μρ} δ_{νσ})`;
4. Direct Lichnerowicz `a_2` matrix trace:
   `Tr((1/6) R I_4 - (1/4) R I_4) = -(1/3) R` for all `R : ℂ`! -/
theorem euclidean_clifford_4x4_identities (R : ℂ) :
    (∀ μ : Fin 4, (eucGamma μ).conjTranspose = eucGamma μ) ∧
    (∀ μ ν : Fin 4, eucGamma μ * eucGamma ν + eucGamma ν * eucGamma μ =
      (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4) ∧
    (∀ μ ν : Fin 4, Matrix.trace (eucGamma μ * eucGamma ν) =
      if μ = ν then (4 : ℂ) else 0) ∧
    (∀ μ ν ρ σ : Fin 4, Matrix.trace (eucSigma μ ν * eucSigma ρ σ) =
      4 * ((if μ = σ then (1 : ℂ) else 0) * (if ν = ρ then (1 : ℂ) else 0) -
           (if μ = ρ then (1 : ℂ) else 0) * (if ν = σ then (1 : ℂ) else 0))) ∧
    (Matrix.trace (((1 / 6 : ℂ) * R) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
                   ((-(1 / 4 : ℂ) * R) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) =
      -(1 / 3 : ℂ) * R) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 := by
    simp [Matrix.trace, Matrix.diag]
  refine ⟨eucGamma_hermitian, eucGamma_clifford, htr1, eucGamma_trace_two, ?_, ?_⟩
  · intro μ ν ρ σ
    let d : Fin 4 → Fin 4 → ℂ := fun a b => if a = b then 1 else 0
    have hSig : ∀ a b : Fin 4,
        eucSigma a b = eucGamma a * eucGamma b - (d a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      intro a b
      have hc := eucGamma_clifford a b
      have hba : eucGamma b * eucGamma a =
          (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - eucGamma a * eucGamma b :=
        eq_sub_of_add_eq' hc
      unfold eucSigma
      rw [hba, sub_sub_eq_add_sub, smul_sub, smul_add, smul_smul]
      have hhalf : ((1 / 2 : ℂ) * (if a = b then (2 : ℂ) else 0)) = d a b := by
        by_cases h : a = b <;> simp [d, h]
      rw [hhalf]
      ext i j; simp; ring
    rw [hSig μ ν, hSig ρ σ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1]
    have h4 := eucGamma_trace_four μ ν ρ σ
    rw [Matrix.mul_assoc (eucGamma μ)] at h4
    rw [← Matrix.mul_assoc (eucGamma μ) (eucGamma ν) (eucGamma ρ * eucGamma σ),
        ← Matrix.mul_assoc (eucGamma μ * eucGamma ν) (eucGamma ρ) (eucGamma σ)]
    rw [eucGamma_trace_four μ ν ρ σ, eucGamma_trace_two μ ν, eucGamma_trace_two ρ σ]
    have ht : ∀ a b : Fin 4, (if a = b then (4 : ℂ) else 0) = 4 * d a b := by
      intro a b; by_cases h : a = b <;> simp [d, h]
    rw [ht μ ν, ht ρ σ]
    dsimp only [d]
    ring
  · simp [Matrix.trace, Matrix.diag]
    ring

/-- **Standard Model Sakharov Induced-Gravity Sign Audit & Kabat Edge Decomposition
(`thm:sakharov_ind`, `cor:sakharov_bandwidth_bridge`)**:
Using the exact 1-loop spin weight `W_spin = N_W + ∑_s (1 - 6 ξ_s) - 4 N_V`:
1. Pure 3-generation SM without right-handed neutrinos (`N_W = 45, N_S = 4, N_V = 12`):
   - At conformal Higgs coupling `ξ_H = 1/6`: `W_spin = -3 < 0` (wrong sign for `G_ind > 0`!);
   - At minimal Higgs coupling `ξ_H = 0`: `W_spin = +1 > 0`;
2. Three generations WITH three right-handed Majorana/Dirac neutrinos (`N_W = 48, N_S = 4, N_V = 12`):
   - At conformal Higgs coupling `ξ_H = 1/6`: `W_spin = 0` (exact cancellation!);
   - At minimal Higgs coupling `ξ_H = 0`: `W_spin = +4 > 0`;
3. Kabat (1995) / Donnelly–Wall (2015) decomposition of the spin-1 heat-kernel coefficient:
   `-4 = (+2) + (-6)` (two physical bulk polarizations `+2` minus contact/edge term `-6`). -/
theorem sm_sakharov_sign_and_kabat_audit :
    let spinWeight := fun (N_W : ℝ) (N_S : ℕ) (ξ : Fin N_S → ℝ) (N_V : ℝ) =>
      N_W + (∑ s : Fin N_S, (1 - 6 * ξ s)) - 4 * N_V
    (spinWeight 45 4 (fun _ => 1 / 6) 12 = -3) ∧
    (spinWeight 45 4 (fun _ => 0) 12 = 1) ∧
    (spinWeight 48 4 (fun _ => 1 / 6) 12 = 0) ∧
    (spinWeight 48 4 (fun _ => 0) 12 = 4) ∧
    ((-4 : ℝ) = 2 + (-6)) := by
  intro spinWeight
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;>
    (simp [spinWeight]; norm_num)

/-- **Einstein–Cartan Axial Torsion Scale & Exact Static Newtonian Weyl Electric Tensor
(`thm:pleb_einstein`, `eq:ec_torsion`, `eq:weyl_biq_static`)**:
1. Exact Einstein–Cartan axial torsion scale `(1/4)(8π G / c⁴)(ℏ c) = 2π (ℏ G / c³) = 2π ℓ_P²` (signed coefficient `-2π ℓ_P²` for affine torsion `T^λ_{μν}` and `+2π ℓ_P²` for spin-connection contorsion `C_{μλν}` in `eq:ec_torsion`)
   (Perez & Rovelli 2006);
2. Static Newtonian Weyl electric tensor `E_{ij}(x, y, z) = (G M / r⁵) (r² δ_{ij} - 3 x_i x_j)`
   with `r = √(x² + y² + z²) > 0`:
   - Exact symmetry `Eᵀ = E` and exact 3D tracelessness `Tr(E) = 0`;
   - Exact quadratic invariant `∑_{i,j} E_{ij}² = 6 (G M / r³)²` and Kretschmann invariant
     `K = (8 / c⁴) ∑_{i,j} E_{ij}² = 48 G² M² / (c⁴ r⁶)`;
   - Exact 3D vacuum divergence law `∂_x E_{00} + ∂_y E_{10} + ∂_z E_{20} = 0` via `HasDerivAt`! -/
theorem einstein_cartan_axial_torsion_and_static_weyl
    {G ℏ c M x y z : ℝ} (hc : c ≠ 0) (hr2_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    let r2 := x ^ 2 + y ^ 2 + z ^ 2
    let r := Real.sqrt r2
    let coord : Fin 3 → ℝ := ![x, y, z]
    let E : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      (G * M / r ^ 5) * ((if i = j then r2 else 0) - 3 * coord i * coord j)
    let ExxFn : ℝ → ℝ := fun u =>
      (G * M) * ((u ^ 2 + y ^ 2 + z ^ 2) - 3 * u ^ 2) * (u ^ 2 + y ^ 2 + z ^ 2) ^ (-(5 / 2 : ℝ))
    let EyxFn : ℝ → ℝ := fun v =>
      (G * M) * (-3 * v * x) * (x ^ 2 + v ^ 2 + z ^ 2) ^ (-(5 / 2 : ℝ))
    let EzxFn : ℝ → ℝ := fun w =>
      (G * M) * (-3 * w * x) * (x ^ 2 + y ^ 2 + w ^ 2) ^ (-(5 / 2 : ℝ))
    ((1 / 4 : ℝ) * (8 * Real.pi * G / c ^ 4) * (ℏ * c) = 2 * Real.pi * (ℏ * G / c ^ 3)) ∧
    (E.transpose = E) ∧
    (Matrix.trace E = 0) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, (E i j) ^ 2) = 6 * (G * M / r ^ 3) ^ 2) ∧
    ((8 / c ^ 4) * (∑ i : Fin 3, ∑ j : Fin 3, (E i j) ^ 2) = 48 * G ^ 2 * M ^ 2 / (c ^ 4 * r ^ 6)) ∧
    (∃ dEx dEy dEz : ℝ,
      HasDerivAt ExxFn dEx x ∧ HasDerivAt EyxFn dEy y ∧ HasDerivAt EzxFn dEz z ∧
      dEx + dEy + dEz = 0) := by
  intro r2 r coord E ExxFn EyxFn EzxFn
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr0 : r ≠ 0 := ne_of_gt hr_pos
  have hr2_0 : r2 ≠ 0 := ne_of_gt hr2_pos
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2_pos)
  have hsum_sq : (∑ i : Fin 3, ∑ j : Fin 3, (E i j) ^ 2) = 6 * (G * M / r ^ 3) ^ 2 := by
    simp only [E, coord, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hnum :
        ((r2 - 3 * x * x) ^ 2 + (-3 * x * y) ^ 2 + (-3 * x * z) ^ 2 +
         ((-3 * y * x) ^ 2 + (r2 - 3 * y * y) ^ 2 + (-3 * y * z) ^ 2) +
         ((-3 * z * x) ^ 2 + (-3 * z * y) ^ 2 + (r2 - 3 * z * z) ^ 2)) = 6 * r2 ^ 2 := by
      simp only [r2]; ring
    have hfac :
        ((G * M / r ^ 5 * (r2 - 3 * x * x)) ^ 2 + (G * M / r ^ 5 * (0 - 3 * x * y)) ^ 2 +
          (G * M / r ^ 5 * (0 - 3 * x * z)) ^ 2 +
         ((G * M / r ^ 5 * (0 - 3 * y * x)) ^ 2 + (G * M / r ^ 5 * (r2 - 3 * y * y)) ^ 2 +
          (G * M / r ^ 5 * (0 - 3 * y * z)) ^ 2) +
         ((G * M / r ^ 5 * (0 - 3 * z * x)) ^ 2 + (G * M / r ^ 5 * (0 - 3 * z * y)) ^ 2 +
          (G * M / r ^ 5 * (r2 - 3 * z * z)) ^ 2)) =
        (G * M / r ^ 5) ^ 2 * (6 * r2 ^ 2) := by
      rw [← hnum]; ring
    have heq : (∑ i : Fin 3, ∑ j : Fin 3, (E i j) ^ 2) =
        (G * M / r ^ 5) ^ 2 * (6 * r2 ^ 2) := by
      simpa only [E, coord, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq] using hfac
    simpa only [E, coord, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq] using
      (by
        rw [heq, ← hr_sq]
        field_simp [hr0] : (∑ i : Fin 3, ∑ j : Fin 3, (E i j) ^ 2) = 6 * (G * M / r ^ 3) ^ 2)
  refine ⟨?_, ?_, ?_, hsum_sq, ?_, ?_⟩
  · field_simp [hc]; ring
  · ext i j
    change E j i = E i j
    simp only [E]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  · simp only [E, coord, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, r2]
    ring
  · rw [hsum_sq]; field_simp [hc, hr0]; ring
  · -- Compute exact partial derivatives `∂_x E_{00}, ∂_y E_{10}, ∂_z E_{20}` via `HasDerivAt`:
    -- `∂_x ExxFn`:
    have hgx : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2 + z ^ 2) (2 * x) x := by
      have h1 := ((hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))).add (hasDerivAt_const x (z ^ 2))
      convert h1 using 1; ring
    have hpx : HasDerivAt (fun u : ℝ => (u ^ 2 + y ^ 2 + z ^ 2) ^ (-(5 / 2 : ℝ)))
        (2 * x * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1)) x := by
      simpa only [r2] using hgx.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hr2_0)
    have hnx : HasDerivAt (fun u : ℝ => (G * M) * ((u ^ 2 + y ^ 2 + z ^ 2) - 3 * u ^ 2))
        ((G * M) * (-4 * x)) x := by
      have h1 := (hgx.sub ((hasDerivAt_pow 2 x).const_mul 3)).const_mul (G * M)
      convert h1 using 1; ring
    have hEx : HasDerivAt ExxFn
        ((G * M) * (-4 * x) * r2 ^ (-(5 / 2 : ℝ)) +
         (G * M) * (r2 - 3 * x ^ 2) * (2 * x * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1))) x :=
      hnx.mul hpx
    -- `∂_y EyxFn`:
    have hgy : HasDerivAt (fun v : ℝ => x ^ 2 + v ^ 2 + z ^ 2) (2 * y) y := by
      have h1 := ((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y)).add (hasDerivAt_const y (z ^ 2))
      convert h1 using 1; ring
    have hpy : HasDerivAt (fun v : ℝ => (x ^ 2 + v ^ 2 + z ^ 2) ^ (-(5 / 2 : ℝ)))
        (2 * y * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1)) y := by
      simpa only [r2] using hgy.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hr2_0)
    have hny : HasDerivAt (fun v : ℝ => (G * M) * (-3 * v * x)) ((G * M) * (-3 * x)) y := by
      have h1 := (((hasDerivAt_id' y).const_mul (-3)).mul_const x).const_mul (G * M)
      convert h1 using 1; ring
    have hEy : HasDerivAt EyxFn
        ((G * M) * (-3 * x) * r2 ^ (-(5 / 2 : ℝ)) +
         (G * M) * (-3 * y * x) * (2 * y * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1))) y :=
      hny.mul hpy
    -- `∂_z EzxFn`:
    have hgz : HasDerivAt (fun w : ℝ => x ^ 2 + y ^ 2 + w ^ 2) (2 * z) z := by
      have h1 := ((hasDerivAt_const z (x ^ 2)).add (hasDerivAt_const z (y ^ 2))).add (hasDerivAt_pow 2 z)
      convert h1 using 1; ring
    have hpz : HasDerivAt (fun w : ℝ => (x ^ 2 + y ^ 2 + w ^ 2) ^ (-(5 / 2 : ℝ)))
        (2 * z * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1)) z := by
      simpa only [r2] using hgz.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hr2_0)
    have hnz : HasDerivAt (fun w : ℝ => (G * M) * (-3 * w * x)) ((G * M) * (-3 * x)) z := by
      have h1 := (((hasDerivAt_id' z).const_mul (-3)).mul_const x).const_mul (G * M)
      convert h1 using 1; ring
    have hEz : HasDerivAt EzxFn
        ((G * M) * (-3 * x) * r2 ^ (-(5 / 2 : ℝ)) +
         (G * M) * (-3 * z * x) * (2 * z * (-(5 / 2 : ℝ)) * r2 ^ (-(5 / 2 : ℝ) - 1))) z :=
      hnz.mul hpz
    refine ⟨_, _, _, hEx, hEy, hEz, ?_⟩
    have hrpow : r2 ^ (-(5 / 2 : ℝ)) = r2 * r2 ^ (-(5 / 2 : ℝ) - 1) := by
      have h1 : (-(5 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ) - 1) := by norm_num
      conv_lhs => rw [h1, Real.rpow_add hr2_pos, Real.rpow_one]
    rw [hrpow]
    have hsum_xyz : x ^ 2 + y ^ 2 + z ^ 2 = r2 := rfl
    linear_combination (15 * G * M * x * r2 ^ (-(5 / 2 : ℝ) - 1)) * hsum_xyz

/-- Explicit Kronecker tensor product of finite-dimensional complex matrices
`kronProd A B` on `Fin dA × Fin dB`. -/
def kronProd {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

lemma kronProd_mul {dA dB : ℕ}
    (A X : Matrix (Fin dA) (Fin dA) ℂ) (B Y : Matrix (Fin dB) (Fin dB) ℂ) :
    kronProd A B * kronProd X Y = kronProd (A * X) (B * Y) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kronProd, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k2 _
  ring

lemma kronProd_conjTranspose {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (kronProd A B).conjTranspose = kronProd A.conjTranspose B.conjTranspose := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [kronProd, Matrix.conjTranspose_apply]

/-- Partial transpose on subsystem B of a bipartite matrix on `Fin dA × Fin dB`. -/
def partialTransposeB {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

lemma partialTransposeB_kronProd {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    partialTransposeB (kronProd A B) = kronProd A B.transpose := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [partialTransposeB, kronProd]

lemma partialTransposeB_sum {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeB (∑ k ∈ s, f k) = ∑ k ∈ s, partialTransposeB (f k) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [partialTransposeB, Matrix.sum_apply]

lemma partialTransposeB_smul {dA dB : ℕ} (c : ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeB (c • ρ) = c • partialTransposeB ρ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [partialTransposeB]

/-- Positive semidefiniteness of `A * ρ * Aᴴ` whenever `ρ` is PSD. -/
lemma posSemidef_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) :
    (A * ρ * A.conjTranspose).PosSemidef := by
  simpa [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same A

/-- Every PSD complex matrix admits a spectral/Cholesky factorization `A = Sᴴ * S`. -/
lemma posSemidef_exists_factor {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix (Fin d) (Fin d) ℂ, S.conjTranspose * S = A := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  refine ⟨D * U.conjTranspose, ?_⟩
  have hD_herm : D.conjTranspose = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  have hspec : U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * U.conjTranspose = A := by
    have hs := hA.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs.symm
  calc (D * U.conjTranspose).conjTranspose * (D * U.conjTranspose)
      = U * (D.conjTranspose * D) * U.conjTranspose := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * U.conjTranspose := by
          rw [hD_herm, hD_sq]
    _ = A := hspec

/-- Kronecker product of two PSD matrices is PSD. -/
lemma kronProd_posSemidef {dA dB : ℕ}
    {A : Matrix (Fin dA) (Fin dA) ℂ} {B : Matrix (Fin dB) (Fin dB) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronProd A B).PosSemidef := by
  obtain ⟨SA, hSA⟩ := posSemidef_exists_factor hA
  obtain ⟨SB, hSB⟩ := posSemidef_exists_factor hB
  have hEq : kronProd A B = (kronProd SA SB).conjTranspose * (kronProd SA SB) := by
    rw [kronProd_conjTranspose, kronProd_mul, hSA, hSB]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (kronProd SA SB)

/-- Separability predicate for finite-dimensional bipartite positive-semidefinite operators on
`Fin dA × Fin dB`: convex combination of **positive-semidefinite** tensor-product local operators
`ρA k ⊗ ρB k`. Requiring `PosSemidef` on every local factor makes the predicate physically
non-vacuous (excluding entangled states such as `|Φ+⟩⟨Φ+|`, proved below via Peres–Horodecki PPT). -/
def IsSeparableBipartite {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (K : ℕ) (p : Fin K → ℝ)
    (ρA : Fin K → Matrix (Fin dA) (Fin dA) ℂ)
    (ρB : Fin K → Matrix (Fin dB) (Fin dB) ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    (∀ k, (ρA k).PosSemidef) ∧ (∀ k, (ρB k).PosSemidef) ∧
    ρ = ∑ k, (p k : ℂ) • kronProd (ρA k) (ρB k)

/-- **Peres–Horodecki PPT Necessity (`thm:rad_trichotomy`; Peres, *PRL* 77, 1413 (1996))**:
Every separable bipartite operator `IsSeparableBipartite ρ` has a positive-semidefinite
partial transpose `partialTransposeB ρ`. -/
theorem separable_implies_ppt {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hSep : IsSeparableBipartite ρ) :
    (partialTransposeB ρ).PosSemidef := by
  rcases hSep with ⟨K, p, ρA, ρB, hp_nn, _, hA_psd, hB_psd, hρ⟩
  rw [hρ, partialTransposeB_sum]
  refine Matrix.posSemidef_sum Finset.univ (fun k _ => ?_)
  rw [partialTransposeB_smul, partialTransposeB_kronProd]
  have hterm : (kronProd (ρA k) (ρB k).transpose).PosSemidef :=
    kronProd_posSemidef (hA_psd k) (hB_psd k).transpose
  have hsq : ((Real.sqrt (p k) : ℂ) • (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)) *
      kronProd (ρA k) (ρB k).transpose *
      ((Real.sqrt (p k) : ℂ) • (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)).conjTranspose =
      (p k : ℂ) • kronProd (ρA k) (ρB k).transpose := by
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn k)]
  rw [← hsq]
  exact posSemidef_mul_conjTranspose _ _ hterm

/-- **LOCC Separability Preservation Theorem (`thm:rad_trichotomy`, Branch II ⟹ Zero BMV Entanglement)**:
In ANY finite bipartite Hilbert space `ℂ^{dA} ⊗ ℂ^{dB}`, any separable/LOCC completely positive
operation `Λ(ρ) = ∑_m q_m (A_m ⊗ B_m) ρ (A_m ⊗ B_m)ᴴ` (`q_m ≥ 0`, `∑ q_m = 1`, trace-preserving
whenever the Kraus completeness identity `∑_m q_m (A_mᴴ A_m ⊗ B_mᴴ B_m) = I` holds) maps every
separable state `ρ` (with PSD local factors) to a strictly separable state `Λ(ρ)` (with PSD local
factors). Combined with `bellPhiPlus_not_separable`, a classical gravitational mediator (Branch II)
cannot generate bipartite Bell/BMV entanglement from an initially separable state. -/
theorem locc_preserves_separability {dA dB M : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hSep : IsSeparableBipartite ρ)
    (q : Fin M → ℝ) (hq_nn : ∀ m, 0 ≤ q m) (hq_sum : ∑ m, q m = 1)
    (A : Fin M → Matrix (Fin dA) (Fin dA) ℂ)
    (B : Fin M → Matrix (Fin dB) (Fin dB) ℂ) :
    IsSeparableBipartite
      (∑ m : Fin M, (q m : ℂ) •
        (kronProd (A m) (B m) * ρ * (kronProd (A m) (B m)).conjTranspose)) := by
  rcases hSep with ⟨K, p, ρA, ρB, hp_nn, hp_sum, hA_psd, hB_psd, hρ⟩
  let e : Fin (M * K) ≃ Fin M × Fin K := finProdFinEquiv.symm
  refine ⟨M * K,
    fun idx => q (e idx).1 * p (e idx).2,
    fun idx => A (e idx).1 * ρA (e idx).2 * (A (e idx).1).conjTranspose,
    fun idx => B (e idx).1 * ρB (e idx).2 * (B (e idx).1).conjTranspose,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    exact mul_nonneg (hq_nn (e idx).1) (hp_nn (e idx).2)
  · rw [Fintype.sum_equiv e (fun idx => q (e idx).1 * p (e idx).2)
          (fun mk => q mk.1 * p mk.2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hp_sum, mul_one]
    exact hq_sum
  · intro idx
    exact posSemidef_mul_conjTranspose _ _ (hA_psd (e idx).2)
  · intro idx
    exact posSemidef_mul_conjTranspose _ _ (hB_psd (e idx).2)
  · rw [Fintype.sum_equiv e
          (fun idx => ((q (e idx).1 * p (e idx).2 : ℝ) : ℂ) •
            kronProd
              (A (e idx).1 * ρA (e idx).2 * (A (e idx).1).conjTranspose)
              (B (e idx).1 * ρB (e idx).2 * (B (e idx).1).conjTranspose))
          (fun mk => ((q mk.1 * p mk.2 : ℝ) : ℂ) •
            kronProd
              (A mk.1 * ρA mk.2 * (A mk.1).conjTranspose)
              (B mk.1 * ρB mk.2 * (B mk.1).conjTranspose))
          (fun _ => rfl)]
    rw [Fintype.sum_prod_type, hρ]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [kronProd_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    congr 1
    rw [kronProd_mul, kronProd_mul]

/-- The maximally entangled two-qubit Bell state `|Φ+⟩⟨Φ+|` on `Fin 2 × Fin 2`. -/
noncomputable def bellPhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if (p = (0, 0) ∨ p = (1, 1)) ∧ (q = (0, 0) ∨ q = (1, 1)) then (1 : ℂ) / 2 else 0

/-- **Peres–Horodecki Negative Control (`bellPhiPlus_not_separable`)**:
The maximally entangled Bell state `|Φ+⟩⟨Φ+|` is provably **not** `IsSeparableBipartite`,
witnessed by the negative expectation `⟨Ψ⁻| (|Φ+⟩⟨Φ+|)^{T_B} |Ψ⁻⟩ = -1 < 0` on
`|Ψ⁻⟩ = |01⟩ - |10⟩`, proving non-vacuity of `IsSeparableBipartite` and `locc_preserves_separability`. -/
theorem bellPhiPlus_not_separable : ¬ IsSeparableBipartite bellPhiPlus := by
  intro hSep
  have hPPT := separable_implies_ppt hSep
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hge := hPPT.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (partialTransposeB bellPhiPlus).mulVec v = (-1 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, bellPhiPlus, v,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  rw [hval] at hge
  have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.le_def.mp hge).1
  norm_num at hre

/-- **Radiative Trichotomy Quantitative Pillars: Branch 0 Orthogonalization & Branch I Donoghue
1-Loop EFT Quantum Correction (`thm:rad_trichotomy`, `eq:donoghue_eft`)**:
1. **Branch 0 (Finite-time nonlinear orthogonalization):** For any branch splitting `ΔE > 0` and
   `ℏ > 0`, at finite time `t_* = π ℏ / ΔE` the overlap amplitude `cos(ΔE · t_* / (2 ℏ)) = 0`
   (initially non-orthogonal quantum branches become strictly orthogonal in finite time under
   state-dependent semiclassical feedback, enabling deterministic superluminal signaling);
2. **Branch I (Bjerrum-Bohr–Donoghue–Holstein 1-loop EFT correction,
   *PRD* 67, 084033 (2003); Erratum *PRD* 71, 069903 (2005)):**
   With `ℓ_P² = ℏ G / c³`, the 1-loop pure-gravity quantum correction to the scattering-matrix
   Newtonian potential `-(G m₁ m₂ / r) · (41 / (10 π)) (ℓ_P² / r²)` equals
   `-(41 / (10 π)) (G² ℏ m₁ m₂ / (c³ r³)) < 0` (strictly attractive and linear in `ℏ`). -/
theorem radiative_trichotomy_branch0_and_branch1
    {G ℏ c ΔE m₁ m₂ r : ℝ}
    (hG : 0 < G) (hℏ : 0 < ℏ) (hc : 0 < c)
    (hΔE : 0 < ΔE) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr : 0 < r) :
    let t_star := Real.pi * ℏ / ΔE
    let lP2 := ℏ * G / c ^ 3
    let δV_1loop := -(G * m₁ * m₂ / r) * ((41 / (10 * Real.pi)) * (lP2 / r ^ 2))
    (Real.cos (ΔE * t_star / (2 * ℏ)) = 0) ∧
    (δV_1loop = -(41 / (10 * Real.pi)) * (G ^ 2 * ℏ * m₁ * m₂ / (c ^ 3 * r ^ 3))) ∧
    (δV_1loop < 0) := by
  intro t_star lP2 δV_1loop
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hΔE0 : ΔE ≠ 0 := ne_of_gt hΔE
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : ΔE * t_star / (2 * ℏ) = Real.pi / 2 := by
    simp only [t_star]
    field_simp [hℏ0, hΔE0]
  have hV : δV_1loop = -(41 / (10 * Real.pi)) * (G ^ 2 * ℏ * m₁ * m₂ / (c ^ 3 * r ^ 3)) := by
    simp only [δV_1loop, lP2]
    field_simp [hc0, hr0, hpi]
  refine ⟨by rw [harg, Real.cos_pi_div_two], hV, ?_⟩
  rw [hV]
  have hpos : 0 < (41 / (10 * Real.pi)) * (G ^ 2 * ℏ * m₁ * m₂ / (c ^ 3 * r ^ 3)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  linarith

end SGM.Fields

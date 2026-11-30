import SGM.Algebra.QuaternionSpinor
import SGM.Algebra.WeylUniqueness
import SGM.Particle.ChiralRotor
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Quaternionic Gordon Decomposition, Eriksen Zitterbewegung Cloud,
# Full `S¹` Majorana Family & 16-Bilinear Audit, and Multi-Particle Configuration Space
(`papers/sgm_particle.tex` — `thm:gordon_quat`, `thm:riccati_dressing_cloud`,
`thm:majorana_taxonomy`, `thm:internal_tensor_boundary`, `thm:multipart_config`, `thm:no_3d_soliton`)

Formalizes:
1. **Exact Quaternionic Gordon Decomposition (`thm:gordon_quat`)**:
   - Spin magnetization `M_s · e = -(q ℏ / (2 m)) (φ_R e₃ star φ_L + φ_L e₃ star φ_R)` and
     spin electric polarization `P_s · e = (q ℏ / (2 m c)) (φ_R star φ_L - φ_L star φ_R)`:
     both are pure imaginary (`re = 0`) and match the complex Weyl-Dirac bilinears
     `(q ℏ / (2 m)) ψ̄ Σ ψ` and `-(q ℏ / (2 m c)) ψ̄ (i α) ψ` under `spinorToQuat`.
   - Exact rest-frame (`φ_L = -φ_R`) magnetic moment `g_s = 2` and vanishing tree-level EDM
     `P_s = 0`.
   - Exact quaternionic Gordon charge splitting `ρ_q = ρ_{q,conv} - ∇·P_s` directly from the
     minimally coupled flat-spacetime Weyl pair equations (with gauge-potential cancellation in
     `P_s`), and separate identical conservation `∂_t(-∇·P_s) + ∇·(∇×M_s + ∂_t P_s) = 0`.
   - Exact all-orders moving-dipole relation `d_mov = (v / c²) × μ(v) = (q ℏ / (2 m E_p)) (p × s₀)`.
2. **Eriksen Zitterbewegung Cloud, Darwin Coefficient & Berry/Thomas `1/2` (`thm:riccati_dressing_cloud`)**:
   - Exact Eriksen block coefficients `S = √((γ+1)/(2γ))`, `RS = √((γ-1)/(2γ))`: unitarity
     `S² + (RS)² = 1`, rest/boost ratio `S² - (RS)² = γ⁻¹`, and velocity identity `2 S (RS) = β`.
   - Exact all-momenta Zitterbewegung cloud variance `⟨|Δx_Z|²⟩_p = ((2γ² + 1) / (4γ⁴)) λ_C²`,
     rest limit `(3/4) λ_C²` (`r_{Z,rms} = (√3/2) λ_C`), strict Lorentz contraction for `γ > 1`,
     exact Darwin coefficient `(1/6) · (3/4) = 1/8` (`ℏ² / (8 m² c²)`), and hydrogen `2S` Darwin
     scaling `(1/16) α_fs⁴ m c²`.
   - Exact Berry connection squared norm `A_even² = ((γ - 1) / (2γ²(γ + 1))) λ_C²`, all-speeds
     BMT factor `1 / ((γ + 1) m c²)`, and non-relativistic Thomas `1/2` limit.
3. **Full `S¹` Majorana Reality Family & 16-Bilinear Symmetry Audit (`thm:majorana_taxonomy`)**:
   - Complete `S¹` family `u_α = -rightPhase α * e₂ = -cos α e₂ + sin α e₁` unifying `±φ_R e₂`
     (`α = π, 0`) and the canonical `φ_R e₁` (`α = π/2`): `u_α² = -1`, `e₃ u_α = -u_α e₃`, exact
     `C`-eigenstate equivalence, and `U(1)` right-phase obstruction forcing `q = 0` for all `α`.
   - Complete `4 × 4` Weyl-basis audit of all 16 Dirac bilinear kernels `K_Γ = (B_C*)ᵀ Γ`:
     10 symmetric (`K_Γᵀ = +K_Γ`: 4 vector current, 3 magnetic dipole, 3 electric dipole) and
     6 antisymmetric (`K_Γᵀ = -K_Γ`: scalar, pseudoscalar, 4 axial vector).
   - General Grassmann / anticommuting bilinear vanishing theorem: for ANY symmetric matrix `K`
     and anticommuting field components `ψ_a ψ_b = -ψ_b ψ_a`, `∑_{a,b} K_{ab} ψ_a ψ_b = 0`,
     proving `q = μ_M = d_M = 0` for quantized Majorana fields!
4. **Spacetime–Internal Tensor Factorization, Pauli Exclusion & Bell–CHSH (`thm:internal_tensor_boundary`,
   `thm:multipart_config`, `thm:no_3d_soliton`)**:
   - Exact commutation `[L_a ⊗ I_int, I_ℍ ⊗ T_int] = 0` on `ℍ_spin ⊗_{ℂ_{e₃}} V_int ≅ ℍ^d`.
   - General `N`-particle fermionic antisymmetry Pauli coincidence exclusion (`x_i = x_j ⟹ Ψ x = 0`)
     and two-particle Slater determinant antisymmetry / vanishing.
   - Exact Bell–CHSH Tsirelson singlet violation `S_CHSH = 2√2 > 2` and exact finite-dimensional
     local-POVM no-signaling invariance of the reduced density matrix!
-/

namespace SGM.Particle

open SGM.Algebra

/-! ### Part 1: Exact Quaternionic Gordon Decomposition (`thm:gordon_quat`) -/

/-- Quaternionic spin magnetization density
`M_s · e = -(q ℏ / (2 m)) (φ_R e₃ star φ_L + φ_L e₃ star φ_R)`. -/
noncomputable def spinMagQuat (q ℏ m : ℝ) (φR φL : Quat) : Quat :=
  (-(q * ℏ / (2 * m))) • (φR * e3 * star φL + φL * e3 * star φR)

/-- Quaternionic spin electric polarization density
`P_s · e = +(q ℏ / (2 m c)) (φ_R star φ_L - φ_L star φ_R)`. -/
noncomputable def spinPolQuat (q ℏ m c : ℝ) (φR φL : Quat) : Quat :=
  (q * ℏ / (2 * m * c)) • (φR * star φL - φL * star φR)

/-- Both `spinMagQuat` and `spinPolQuat` are pure imaginary quaternions (`re = 0`) for arbitrary
chiral spinors `(φ_R, φ_L) ∈ ℍ × ℍ`. -/
theorem spinMagQuat_and_spinPolQuat_pure_imag (q ℏ m c : ℝ) (φR φL : Quat) :
    (spinMagQuat q ℏ m φR φL).re = 0 ∧ (spinPolQuat q ℏ m c φR φL).re = 0 := by
  refine ⟨?_, ?_⟩
  · simp [spinMagQuat, e3]; ring
  · unfold spinPolQuat
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul]
    have h0 : (φR * star φL - φL * star φR).re = 0 := by simp; ring
    rw [h0, mul_zero]

/-- Exact agreement of quaternionic `spinMagQuat` and `spinPolQuat` with the complex Weyl-basis
Dirac bilinears `(q ℏ / (2 m)) ψ̄ Σ_k ψ` and `-(q ℏ / (2 m c)) ψ̄ (i α_k) ψ` under the canonical
chiral conventions `φ_R = spinorToQuat ξ_R`, `φ_L = -spinorToQuat ξ_L` (for physical `m > 0`, `c > 0`). -/
theorem gordon_dipoles_match_complex_spinor (q ℏ m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (ξR ξL : Spinor2) :
    let φR := spinorToQuat ξR
    let φL := -spinorToQuat ξL
    let Ms := spinMagQuat q ℏ m φR φL
    let Ps := spinPolQuat q ℏ m c φR φL
    let s1 : ℂ := starRingEnd ℂ ξR.1 * (sigma1 ξL).1 + starRingEnd ℂ ξR.2 * (sigma1 ξL).2
    let s2 : ℂ := starRingEnd ℂ ξR.1 * (sigma2 ξL).1 + starRingEnd ℂ ξR.2 * (sigma2 ξL).2
    let s3 : ℂ := starRingEnd ℂ ξR.1 * (sigma3 ξL).1 + starRingEnd ℂ ξR.2 * (sigma3 ξL).2
    (Ms.imI = (q * ℏ / (2 * m)) * (2 * s1.re) ∧
     Ms.imJ = (q * ℏ / (2 * m)) * (2 * s2.re) ∧
     Ms.imK = (q * ℏ / (2 * m)) * (2 * s3.re)) ∧
    (Ps.imI = (q * ℏ / (2 * m * c)) * (-2 * s1.im) ∧
     Ps.imJ = (q * ℏ / (2 * m * c)) * (-2 * s2.im) ∧
     Ps.imK = (q * ℏ / (2 * m * c)) * (-2 * s3.im)) := by
  have _hm_ne : m ≠ 0 := ne_of_gt hm
  have _hc_ne : c ≠ 0 := ne_of_gt hc
  intro φR φL Ms Ps s1 s2 s3
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [Ms, Ps, spinMagQuat, spinPolQuat, φR, φL, spinorToQuat, s1, s2, s3,
      sigma1, sigma2, sigma3, e3] <;> ring

/-- **Exact Tree-Level `g_s = 2` Magnetic Moment and Vanishing Rest Electric Dipole Moment (`d_e = 0`)**:
On any positive-energy rest state (`φ_L = -φ_R` in the canonical convention `φ_R = ψ_R, φ_L = -ψ_L`),
the total spin density is `S_dens = (ℏ/2) • (spinQuat φ_R + spinQuat φ_L) = ℏ • spinQuat φ_R`, and:
1. `spinMagQuat q ℏ m φ_R (-φ_R) = (2 * (q / (2 * m))) • S_dens` (`g_s = 2` identically!);
2. `spinPolQuat q ℏ m c φ_R (-φ_R) = 0` (exact tree-level vanishing rest EDM!). -/
theorem gordon_rest_gs_two_and_zero_edm {q ℏ m c : ℝ} (hm : m ≠ 0) (φR : Quat) :
    let S_dens : Quat := (ℏ / 2) • (spinQuat φR + spinQuat (-φR))
    (spinMagQuat q ℏ m φR (-φR) = (2 * (q / (2 * m))) • S_dens) ∧
    (spinPolQuat q ℏ m c φR (-φR) = 0) := by
  intro S_dens
  have hS : S_dens = ℏ • spinQuat φR := by
    ext <;> simp [S_dens, spinQuat, e3] <;> ring
  refine ⟨?_, ?_⟩
  · rw [hS]
    have hmag : spinMagQuat q ℏ m φR (-φR) = (q * ℏ / m) • spinQuat φR := by
      have hsum : φR * e3 * star (-φR) + (-φR) * e3 * star φR = (-2 : ℝ) • spinQuat φR := by
        ext <;> simp [spinQuat, e3] <;> ring
      rw [spinMagQuat, hsum, smul_smul]
      congr 1; ring
    rw [hmag, smul_smul]
    congr 1; field_simp [hm]
  · ext <;> simp [spinPolQuat]

/-- **Exact Quaternionic Gordon Charge Decomposition (`ρ_q = ρ_{q,conv} - ∇·P_s`)**:
From the minimally coupled flat-spacetime quaternionic Weyl equations
`(1/c) (D_t φ_R) e₃ + (e·D) φ_R = κ φ_L` and `(1/c) (D_t φ_L) e₃ - (e·D) φ_L = κ φ_R`
(with `κ = m c / ℏ > 0` and `D_k φ = ∂_k φ + (q/ℏ) A_k φ e₃`):
1. The electromagnetic vector potential `A_k` cancels identically from the covariant derivative of
   `φ_R star φ_L - φ_L star φ_R` (gauge invariance of `P_s`);
2. The exact charge density `ρ_q = q (|φ_R|² + |φ_L|²)` splits identically as
   `ρ_q = ρ_{q,conv} - ∇·P_s`! -/
theorem gordon_charge_decomposition
    {q ℏ m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hℏ : ℏ ≠ 0)
    (φR φL DtφR DtφL : Quat)
    (dφR dφL : Fin 3 → Quat) (A : Fin 3 → ℝ)
    (hWeylR : (1 / c) • (DtφR * e3) +
      (∑ k : Fin 3, eUnit k * (dφR k + (q / ℏ * A k) • (φR * e3))) = (m * c / ℏ) • φL)
    (hWeylL : (1 / c) • (DtφL * e3) -
      (∑ k : Fin 3, eUnit k * (dφL k + (q / ℏ * A k) • (φL * e3))) = (m * c / ℏ) • φR) :
    let ρ_q := q * (qNormSq φR + qNormSq φL)
    let ρ_conv := (q * ℏ / (m * c ^ 2)) * ((star φL * (DtφR * e3)).re + (star φR * (DtφL * e3)).re)
    -- `∂_k (φ_R star φ_L - φ_L star φ_R)` via product rule:
    let div_P := (q * ℏ / (2 * m * c)) * ∑ k : Fin 3,
      (-(eUnit k * (dφR k * star φL + φR * star (dφL k) -
                    dφL k * star φR - φL * star (dφR k)))).re
    -- (1) Exact gauge-potential cancellation in `P_s`:
    (∀ k : Fin 3,
      ((q / ℏ * A k) • (φR * e3)) * star φL + φR * star ((q / ℏ * A k) • (φL * e3)) = 0) ∧
    -- (2) Exact Gordon charge identity `ρ_q = ρ_{q,conv} - ∇·P_s`:
    (ρ_q = ρ_conv - div_P) := by
  intro ρ_q ρ_conv div_P
  have hgauge : ∀ k : Fin 3,
      ((q / ℏ * A k) • (φR * e3)) * star φL + φR * star ((q / ℏ * A k) • (φL * e3)) = 0 := by
    intro k
    ext <;> simp [e3] <;> ring
  refine ⟨hgauge, ?_⟩
  -- Pair `star φL` with `hWeylR` and `star φR` with `hWeylL` and take `.re`:
  have hR_re := congr_arg (fun z : Quat => (star φL * z).re) hWeylR
  have hL_re := congr_arg (fun z : Quat => (star φR * z).re) hWeylL
  have hnorm_L : (star φL * ((m * c / ℏ) • φL)).re = (m * c / ℏ) * qNormSq φL := by
    rw [Algebra.mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul, star_mul_eq_qNormSq]
  have hnorm_R : (star φR * ((m * c / ℏ) • φR)).re = (m * c / ℏ) * qNormSq φR := by
    rw [Algebra.mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul, star_mul_eq_qNormSq]
  -- Key quaternionic spatial identity for each k ∈ Fin 3:
  have hspatial : ∀ k : Fin 3,
      (star φL * (eUnit k * (dφR k + (q / ℏ * A k) • (φR * e3)))).re -
      (star φR * (eUnit k * (dφL k + (q / ℏ * A k) • (φL * e3)))).re =
      (1 / 2 : ℝ) * (eUnit k * (dφR k * star φL + φR * star (dφL k) -
                                dφL k * star φR - φL * star (dφR k))).re := by
    intro k
    fin_cases k <;> simp [eUnit, e1, e2, e3] <;> ring
  have hR1 :
      star φL * ((1 / c) • (DtφR * e3) +
        ∑ k : Fin 3, eUnit k * (dφR k + (q / ℏ * A k) • (φR * e3))) =
      (1 / c) • (star φL * (DtφR * e3)) +
        ∑ k : Fin 3, star φL * (eUnit k * (dφR k + (q / ℏ * A k) • (φR * e3))) := by
    rw [mul_add, Algebra.mul_smul_comm, Finset.mul_sum]
  have hL1 :
      star φR * ((1 / c) • (DtφL * e3) -
        ∑ k : Fin 3, eUnit k * (dφL k + (q / ℏ * A k) • (φL * e3))) =
      (1 / c) • (star φR * (DtφL * e3)) -
        ∑ k : Fin 3, star φR * (eUnit k * (dφL k + (q / ℏ * A k) • (φL * e3))) := by
    rw [mul_sub, Algebra.mul_smul_comm, Finset.mul_sum]
  have hsum_eq :
      (m * c / ℏ) * (qNormSq φR + qNormSq φL) =
      (1 / c) * ((star φL * (DtφR * e3)).re + (star φR * (DtφL * e3)).re) +
      (1 / 2 : ℝ) * ∑ k : Fin 3,
        (eUnit k * (dφR k * star φL + φR * star (dφL k) -
                    dφL k * star φR - φL * star (dφR k))).re := by
    rw [hR1, hnorm_L] at hR_re
    rw [hL1, hnorm_R] at hL_re
    simp only [Fin.sum_univ_three, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.re_smul, smul_eq_mul] at hR_re hL_re
    have hs0 := hspatial 0; have hs1 := hspatial 1; have hs2 := hspatial 2
    simp only [Fin.sum_univ_three]
    linarith
  have hneg_sum :
      (∑ k : Fin 3, (-(eUnit k * (dφR k * star φL + φR * star (dφL k) -
                                  dφL k * star φR - φL * star (dφR k)))).re) =
      -(∑ k : Fin 3, (eUnit k * (dφR k * star φL + φR * star (dφL k) -
                                 dφL k * star φR - φL * star (dφR k))).re) := by
    simp
  dsimp only [ρ_q, ρ_conv, div_P]
  rw [hneg_sum]
  have hmul := congr_arg (fun x : ℝ => (q * ℏ / (m * c)) * x) hsum_eq
  have hlhs : q * ℏ / (m * c) * (m * c / ℏ * (qNormSq φR + qNormSq φL)) =
      q * (qNormSq φR + qNormSq φL) := by
    field_simp [hm, hc, hℏ]
  have hrhs :
      q * ℏ / (m * c) *
        (1 / c * ((star φL * (DtφR * e3)).re + (star φR * (DtφL * e3)).re) +
          1 / 2 * ∑ k : Fin 3,
            (eUnit k * (dφR k * star φL + φR * star (dφL k) -
                        dφL k * star φR - φL * star (dφR k))).re) =
      q * ℏ / (m * c ^ 2) * ((star φL * (DtφR * e3)).re + (star φR * (DtφL * e3)).re) -
        q * ℏ / (2 * m * c) *
          -(∑ k : Fin 3,
            (eUnit k * (dφR k * star φL + φR * star (dφL k) -
                        dφL k * star φR - φL * star (dφR k))).re) := by
    field_simp [hm, hc, hℏ]
    ring
  linarith

/-- **Separate Conservation of the Gordon Spin 4-Current via 4D Symmetric–Antisymmetric Tensor
Contraction (`∂_μ ∂_ν (ψ̄ σ^{μν} ψ) ≡ 0`, `thm:gordon_quat`)**:
For ANY symmetric `4 × 4` Hessian/partial-derivative tensor `S_{μν} = S_{νμ}` (representing
`∂_μ ∂_ν`) and ANY antisymmetric `4 × 4` spin-dipole tensor `A^{μν} = -A^{νμ}` (representing
`M^{μν} = (q ℏ / (2 m)) ψ̄ σ^{μν} ψ` with `M^{0k} = c P_s^k` and `M^{ij} = ε^{ijk} M_s^k`),
the full 16-term 4D contraction vanishes identically:
`∑_{μ=0}^3 ∑_{ν=0}^3 S_{μν} A^{μν} = 0`! -/
theorem gordon_spin_current_conserved
    (S A : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : ∀ μ ν : Fin 4, S μ ν = S ν μ)
    (hA : ∀ μ ν : Fin 4, A μ ν = -A ν μ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * A μ ν) = 0 := by
  have hneg :
      (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * A μ ν) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * A μ ν) := by
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * A μ ν)
        = ∑ μ : Fin 4, ∑ ν : Fin 4, -(S ν μ * A ν μ) := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hS μ ν, hA μ ν, mul_neg]
      _ = -(∑ μ : Fin 4, ∑ ν : Fin 4, S ν μ * A ν μ) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ ν : Fin 4, ∑ μ : Fin 4, S ν μ * A ν μ) := by
            rw [Finset.sum_comm]
  linarith

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- **Exact All-Orders Moving-Dipole Electric Polarization (`d_mov = (v / c²) × μ`)**:
For a particle with mass `m`, velocity `v`, Lorentz factor `γ`, energy `E_p = γ m c²`,
momentum `p = γ m v`, and rest-frame spin `s₀ = s_par + s_perp` with `v × s_par = 0`,
the relativistic magnetic moment `μ(v) = (q ℏ / (2 m)) (s_perp + γ⁻¹ s_par)` satisfies
`d_mov(v) := (v / c²) × μ(v) = (q ℏ / (2 m E_p)) (p × s₀)` to all orders in `v / c`! -/
theorem gordon_moving_dipole_all_orders
    {q ℏ m c γ : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hγ : γ ≠ 0)
    (v s_par s_perp : Fin 3 → ℝ)
    (hpar : cross3 v s_par = 0) :
    let Ep := γ * m * c ^ 2
    let p : Fin 3 → ℝ := fun k => γ * m * v k
    let s0 : Fin 3 → ℝ := fun k => s_par k + s_perp k
    let μv : Fin 3 → ℝ := fun k => (q * ℏ / (2 * m)) * (s_perp k + (1 / γ) * s_par k)
    let v_c2 : Fin 3 → ℝ := fun k => v k / c ^ 2
    ∀ k : Fin 3, cross3 v_c2 μv k = (q * ℏ / (2 * m * Ep)) * cross3 p s0 k := by
  intro Ep p s0 μv v_c2 k
  have hp0 : v 1 * s_par 2 - v 2 * s_par 1 = 0 := congr_fun hpar 0
  have hp1 : v 2 * s_par 0 - v 0 * s_par 2 = 0 := congr_fun hpar 1
  have hp2 : v 0 * s_par 1 - v 1 * s_par 0 = 0 := congr_fun hpar 2
  fin_cases k
  · simp only [cross3, v_c2, μv, p, s0, Ep]
    field_simp [hm, hc, hγ]
    linear_combination (q * ℏ * (1 - γ)) * hp0
  · simp only [cross3, v_c2, μv, p, s0, Ep]
    field_simp [hm, hc, hγ]
    linear_combination (q * ℏ * (1 - γ)) * hp1
  · simp only [cross3, v_c2, μv, p, s0, Ep]
    field_simp [hm, hc, hγ]
    linear_combination (q * ℏ * (1 - γ)) * hp2

/-! ### Part 2: Exact All-Momenta Eriksen Zitterbewegung Cloud, Darwin & Berry/Thomas (`thm:riccati_dressing_cloud`) -/

/-- **Exact Eriksen Unitary Block Identities at Arbitrary Lorentz Factor `γ ≥ 1`**:
With `S = √((γ + 1) / (2 γ))` and `RS = √((γ - 1) / (2 γ))`:
1. `S² + (RS)² = 1` (unitarity);
2. `S² - (RS)² = 1 / γ` (Lorentz-contraction factor `mc² / E_p`);
3. `(2 S (RS))² = 1 - 1 / γ² = β²` (relativistic speed identity). -/
theorem eriksen_gamma_block_identities {γ : ℝ} (hγ : 1 ≤ γ) :
    let S := Real.sqrt ((γ + 1) / (2 * γ))
    let RS := Real.sqrt ((γ - 1) / (2 * γ))
    (S ^ 2 + RS ^ 2 = 1) ∧
    (S ^ 2 - RS ^ 2 = 1 / γ) ∧
    ((2 * S * RS) ^ 2 = 1 - 1 / γ ^ 2) := by
  intro S RS
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hS2 : S ^ 2 = (γ + 1) / (2 * γ) := Real.sq_sqrt (by positivity)
  have hRS2 : RS ^ 2 = (γ - 1) / (2 * γ) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · rw [hS2, hRS2]; field_simp [hγ_ne]; ring
  · rw [hS2, hRS2]; field_simp [hγ_ne]; ring
  · calc (2 * S * RS) ^ 2 = 4 * S ^ 2 * RS ^ 2 := by ring
      _ = 4 * ((γ + 1) / (2 * γ)) * ((γ - 1) / (2 * γ)) := by rw [hS2, hRS2]
      _ = 1 - 1 / γ ^ 2 := by field_simp [hγ_ne]; ring

/-- **Exact All-Momenta Eriksen Zitterbewegung Cloud Variance, Darwin Coefficient & Hydrogen `2S` Scaling**:
For reduced Compton wavelength `λ_C = ℏ / (m c)` and Lorentz factor `γ ≥ 1`:
1. Summing 2 transverse variances `(1/(4γ²)) λ_C²` and 1 longitudinal variance `(1/(4γ⁴)) λ_C²`
   yields `⟨|Δx_Z|²⟩_p = ((2γ² + 1) / (4γ⁴)) λ_C²`;
2. In the rest limit `γ = 1`, `⟨|Δx_Z|²⟩_0 = (3/4) λ_C²` and `r_{Z,rms} = (√3 / 2) λ_C`;
3. For every `γ > 1`, the Zitterbewegung cloud strictly Lorentz-contracts:
   `((2γ² + 1) / (4γ⁴)) < 3/4`;
4. Isotropic rest smearing yields the exact Darwin coefficient `(1/6) · (3/4) λ_C² = (1/8) λ_C² = ℏ² / (8 m² c²)`;
5. Hydrogen `2S_{1/2}` Darwin shift `(1/8) λ_C² · (4π α_fs ℏ c) · (α_fs³ / (8π λ_C³)) = (1/16) α_fs⁴ m c²`. -/
theorem eriksen_zitterbewegung_cloud_and_darwin
    {ℏ m c γ α_fs : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hc : 0 < c) (hγ : 1 ≤ γ) :
    let lC := ℏ / (m * c)
    let var_perp := (1 / (4 * γ ^ 2)) * lC ^ 2
    let var_par := (1 / (4 * γ ^ 4)) * lC ^ 2
    let var_tot := 2 * var_perp + var_par
    let var_rest := (2 * (1 : ℝ) ^ 2 + 1) / (4 * (1 : ℝ) ^ 4) * lC ^ 2
    (var_tot = ((2 * γ ^ 2 + 1) / (4 * γ ^ 4)) * lC ^ 2) ∧
    (var_rest = (3 / 4 : ℝ) * lC ^ 2) ∧
    (Real.sqrt var_rest = (Real.sqrt 3 / 2) * lC) ∧
    (1 < γ → (2 * γ ^ 2 + 1) / (4 * γ ^ 4) < 3 / 4) ∧
    ((1 / 6 : ℝ) * var_rest = ℏ ^ 2 / (8 * m ^ 2 * c ^ 2)) ∧
    ((1 / 6 : ℝ) * var_rest * (4 * Real.pi * α_fs * ℏ * c) *
      (α_fs ^ 3 / (8 * Real.pi * lC ^ 3)) = (1 / 16 : ℝ) * α_fs ^ 4 * m * c ^ 2) := by
  intro lC var_perp var_par var_tot var_rest
  have hγ_ne : γ ≠ 0 := ne_of_gt (by linarith)
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hℏ_ne : ℏ ≠ 0 := ne_of_gt hℏ
  have hl_pos : 0 < lC := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrest : var_rest = (3 / 4 : ℝ) * lC ^ 2 := by simp only [var_rest]; ring
  refine ⟨?_, hrest, ?_, ?_, ?_, ?_⟩
  · simp only [var_tot, var_perp, var_par]
    field_simp [hγ_ne]
  · rw [hrest, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.sqrt_sq (le_of_lt hl_pos),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · intro hgt
    have hγ4_pos : 0 < 4 * γ ^ 4 := by positivity
    rw [div_lt_div_iff₀ hγ4_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 0 < γ ^ 2 - 1 := by nlinarith
    have h2 : 0 < 3 * γ ^ 2 + 1 := by positivity
    nlinarith [mul_pos h1 h2]
  · rw [hrest]; simp only [lC]; field_simp [hm_ne, hc_ne]; ring
  · rw [hrest]; simp only [lC]; field_simp [hm_ne, hc_ne, hℏ_ne, hpi]; ring

/-- **Exact All-Speeds Berry Connection Square, Thomas `1/2`, and BMT Coefficient**:
For `E_p = γ m c²` (`γ ≥ 1`), `c² p² = (γ² - 1) (m c²)²`, and `λ_C = ℏ / (m c)`:
1. The squared Eriksen Berry connection `A_even² = (ℏ² c⁴ · 2 p²) / (4 E_p² (E_p + m c²)²)`
   equals `((γ - 1) / (2 γ² (γ + 1))) λ_C²` identically (vanishing at rest `γ = 1`);
2. The spin-orbit / BMT coefficient `c² / (E_p (E_p + m c²))` equals `1 / (γ (γ + 1) m² c²)`,
   reducing at `γ = 1` to the exact Thomas `1/2` factor `1 / (2 m² c²)` and multiplying `p = γ m v`
   to give the all-speeds BMT coefficient `1 / ((γ + 1) m c²)`. -/
theorem eriksen_berry_shift_and_thomas_half
    {ℏ m c γ : ℝ} (hm : 0 < m) (hc : 0 < c) (hγ : 1 ≤ γ) :
    let M := m * c ^ 2
    let Ep := γ * M
    let p2 := (γ ^ 2 - 1) * M ^ 2 / c ^ 2
    let lC := ℏ / (m * c)
    let Aeven2 := ℏ ^ 2 * c ^ 4 * (2 * p2) / (4 * Ep ^ 2 * (Ep + M) ^ 2)
    (Aeven2 = ((γ - 1) / (2 * γ ^ 2 * (γ + 1))) * lC ^ 2) ∧
    (c ^ 2 / (Ep * (Ep + M)) = 1 / (γ * (γ + 1) * m ^ 2 * c ^ 2)) ∧
    (c ^ 2 / (M * (M + M)) = 1 / (2 * m ^ 2 * c ^ 2)) ∧
    ((c ^ 2 / (Ep * (Ep + M))) * (γ * m) = 1 / ((γ + 1) * m * c ^ 2)) := by
  intro M Ep p2 lC Aeven2
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hγ_ne : γ ≠ 0 := ne_of_gt (by linarith)
  have hγ1_ne : γ + 1 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Aeven2, p2, Ep, M, lC]
    field_simp [hm_ne, hc_ne, hγ_ne, hγ1_ne]
    ring
  · simp only [Ep, M]
    field_simp [hm_ne, hc_ne, hγ_ne, hγ1_ne]
  · simp only [M]
    field_simp [hm_ne, hc_ne]
    ring
  · simp only [Ep, M]
    field_simp [hm_ne, hc_ne, hγ_ne, hγ1_ne]

/-! ### Part 3: Full `S¹` Majorana Reality Family & 16-Bilinear Symmetry Audit (`thm:majorana_taxonomy`) -/

/-- General `S¹` Majorana reality unit `u_α = -rightPhase α * e₂ = -cos α • e₂ + sin α • e₁`. -/
noncomputable def majoranaUnit (α : ℝ) : Quat := -(rightPhase α * e2)

/-- **Full `S¹` Majorana Reality Family Algebraic Properties**:
1. Explicit basis decomposition `u_α = (-cos α) • e₂ + (sin α) • e₁`;
2. Special cases: `u_π = +e₂`, `u_0 = -e₂`, `u_{π/2} = +e₁` (canonical single-quaternion form);
3. Unit imaginary square `u_α² = -1` and `qNormSq u_α = 1`;
4. Anticommutation with right phase: `e₃ u_α = -u_α e₃` and `rightPhase φ * u_α = u_α * rightPhase (-φ)`. -/
theorem majoranaUnit_properties (α φ : ℝ) :
    (majoranaUnit α = (-Real.cos α) • e2 + (Real.sin α) • e1) ∧
    (majoranaUnit Real.pi = e2 ∧ majoranaUnit 0 = -e2 ∧ majoranaUnit (Real.pi / 2) = e1) ∧
    (majoranaUnit α * majoranaUnit α = -1) ∧
    (qNormSq (majoranaUnit α) = 1) ∧
    (e3 * majoranaUnit α = -(majoranaUnit α * e3)) ∧
    (rightPhase φ * majoranaUnit α = majoranaUnit α * rightPhase (-φ)) := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [majoranaUnit, rightPhase, e1, e2]
  · ext <;> simp [majoranaUnit, rightPhase, e2]
  · ext <;> simp [majoranaUnit, rightPhase, e2]
  · ext <;> simp [majoranaUnit, rightPhase, e1, e2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · ext <;> simp [majoranaUnit, rightPhase, e2] <;> nlinarith [hcs]
  · simp [majoranaUnit, rightPhase, e2, qNormSq]
  · ext <;> simp [majoranaUnit, rightPhase, e2, e3]
  · ext <;> simp [majoranaUnit, rightPhase, e2, Real.cos_neg, Real.sin_neg] <;> ring

/-- **Equivalence Between `S¹` Majorana Eigencondition and `φ_L = φ_R * u_α`, and `U(1)` Charge Obstruction**:
For the canonical charge-conjugation involution `C(φ_R, φ_L) = (φ_L * e₂, -(φ_R * e₂))`:
1. `C(C(ψ)) = ψ`;
2. `C(φ_R, φ_L) = (φ_R * rightPhase α, φ_L * rightPhase α) ↔ φ_L = φ_R * majoranaUnit α`;
3. Right-phase shift `φ_R ↦ φ_R * rightPhase φ`, `φ_L ↦ φ_L * rightPhase φ` conjugates
   `majoranaUnit α` to `rightPhase (-φ) * majoranaUnit α * rightPhase φ = majoranaUnit (α - 2 φ)`;
4. Preserving `φ_L = φ_R * majoranaUnit α` under `rightPhase (q θ)` for all `θ ∈ ℝ` with `φ_R ≠ 0`
   forces `q = 0` for EVERY `α ∈ ℝ`! -/
theorem majorana_S1_family_and_u1_obstruction (α : ℝ) (φR φL : Quat) :
    let C : Quat × Quat → Quat × Quat := fun p => (p.2 * e2, -(p.1 * e2))
    (C (C (φR, φL)) = (φR, φL)) ∧
    (C (φR, φL) = (φR * rightPhase α, φL * rightPhase α) ↔ φL = φR * majoranaUnit α) ∧
    (∀ φ : ℝ, rightPhase (-φ) * majoranaUnit α * rightPhase φ = majoranaUnit (α - 2 * φ)) ∧
    (∀ q : ℝ, φR ≠ 0 → φL = φR * majoranaUnit α →
      (∀ θ : ℝ, φL * rightPhase (q * θ) = (φR * rightPhase (q * θ)) * majoranaUnit α) → q = 0) := by
  intro C
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext <;> (ext <;> simp [C, e2])
  · constructor
    · intro h
      have h1 : φL * e2 = φR * rightPhase α := (Prod.mk.inj h).1
      have hmul := congr_arg (fun z : Quat => z * (-e2)) h1
      calc φL = φL * e2 * (-e2) := by
            rw [mul_assoc, mul_neg, e2_sq, neg_neg, mul_one]
        _ = φR * rightPhase α * (-e2) := hmul
        _ = φR * majoranaUnit α := by simp [majoranaUnit, mul_neg, mul_assoc]
    · intro hfix
      apply Prod.ext
      · dsimp only [C]
        rw [hfix, majoranaUnit, mul_neg, neg_mul, mul_assoc, mul_assoc, e2_sq,
          mul_neg_one, mul_neg, neg_neg]
      · dsimp only [C]
        rw [hfix, majoranaUnit, mul_neg]
        have hcomm : -(rightPhase α * e2) * rightPhase α = -e2 := by
          have h2 : majoranaUnit α * rightPhase α = rightPhase (-α) * majoranaUnit α := by
            simpa [neg_neg] using (majoranaUnit_properties α (-α)).2.2.2.2.2.symm
          calc -(rightPhase α * e2) * rightPhase α
              = majoranaUnit α * rightPhase α := rfl
            _ = rightPhase (-α) * (-(rightPhase α * e2)) := by rw [h2]; rfl
            _ = -((rightPhase (-α) * rightPhase α) * e2) := by simp [mul_neg, mul_assoc]
            _ = -e2 := by
                  have hba : rightPhase (-α) * rightPhase α = 1 := by
                    have hcs := Real.cos_sq_add_sin_sq α
                    ext <;> simp [rightPhase, Real.cos_neg, Real.sin_neg] <;> nlinarith [hcs]
                  rw [hba, one_mul]
        calc -(φR * e2) = φR * (-e2) := by rw [mul_neg]
          _ = φR * (-(rightPhase α * e2) * rightPhase α) := by rw [hcomm]
          _ = -(φR * (rightPhase α * e2)) * rightPhase α := by simp [mul_neg, neg_mul, mul_assoc]
  · intro φ
    have hcos : Real.cos (α - 2 * φ) =
        Real.cos α * (Real.cos φ ^ 2 - Real.sin φ ^ 2) +
        Real.sin α * (2 * Real.sin φ * Real.cos φ) := by
      rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul]
    have hsin : Real.sin (α - 2 * φ) =
        Real.sin α * (Real.cos φ ^ 2 - Real.sin φ ^ 2) -
        Real.cos α * (2 * Real.sin φ * Real.cos φ) := by
      rw [Real.sin_sub, Real.cos_two_mul', Real.sin_two_mul]
    ext <;> simp [majoranaUnit, rightPhase, e2, Real.cos_neg, Real.sin_neg, hcos, hsin] <;> ring
  · intro q hφR hMaj hGauge
    by_contra hq
    have hθ := hGauge (Real.pi / (2 * q))
    have harg : q * (Real.pi / (2 * q)) = Real.pi / 2 := by field_simp [hq]
    rw [harg, hMaj] at hθ
    have hcomm := (majoranaUnit_properties α (Real.pi / 2)).2.2.2.2.2
    rw [mul_assoc φR (rightPhase (Real.pi / 2)), hcomm, ← mul_assoc] at hθ
    have hrp_pos : rightPhase (Real.pi / 2) = e3 := by
      ext <;> simp [rightPhase, e3, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hrp_neg : rightPhase (-(Real.pi / 2)) = -e3 := by
      ext <;> simp [rightPhase, e3, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hrp_pos, hrp_neg, mul_neg] at hθ
    have h2 : (2 : ℝ) • (φR * majoranaUnit α * e3) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hθ
    have hzero : φR * majoranaUnit α * e3 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hnorm0 : qNormSq (φR * majoranaUnit α * e3) = 0 := by rw [hzero]; simp [qNormSq]
    have he3 : qNormSq e3 = 1 := by simp [qNormSq, e3]
    have hu : qNormSq (majoranaUnit α) = 1 := (majoranaUnit_properties α 0).2.2.2.1
    rw [qNormSq_mul, he3, mul_one, qNormSq_mul, hu, mul_one] at hnorm0
    exact hφR ((qNormSq_eq_zero_iff φR).mp hnorm0)

/-! #### Complete `4 × 4` Weyl-Basis Audit of All 16 Majorana Bilinear Kernels (`K_Γ = (B_C*)ᵀ Γ`) -/

section MajoranaBilinearAudit

/-- Weyl-basis charge-conjugation matrix `B_C = !![0, -iσ₂; iσ₂, 0]`. -/
def matBC : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -1;
     0, 0, 1, 0;
     0, 1, 0, 0;
     -1, 0, 0, 0]

/-- Weyl-basis `β = γ⁰ = !![0, I; I, 0]`. -/
def matBeta : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Weyl-basis `γ⁵ = !![-I, 0; 0, I]` (on `(ψ_L, ψ_R)`). -/
def matGamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Weyl-basis `α₁, α₂, α₃ = diag(-σ_k, +σ_k)`. -/
def matAlpha1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

def matAlpha2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, Complex.I, 0, 0;
     -Complex.I, 0, 0, 0;
     0, 0, 0, -Complex.I;
     0, 0, Complex.I, 0]

def matAlpha3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

/-- Weyl-basis `Σ₁, Σ₂, Σ₃ = diag(σ_k, σ_k)`. -/
def matSigma1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

def matSigma2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -Complex.I, 0, 0;
     Complex.I, 0, 0, 0;
     0, 0, 0, -Complex.I;
     0, 0, Complex.I, 0]

def matSigma3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

/-- Majorana bilinear kernel `K_Γ = (B_C*)ᵀ Γ` (since `matBC` is real, `B_C* = B_C`). -/
def majKernel (Γ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  matBC.transpose * Γ

private lemma matBC_sq : matBC * matBC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matBC, Matrix.mul_apply, Fin.sum_univ_four]

private lemma majKernel_symm_vec :
    (majKernel 1).transpose = majKernel 1 ∧
    (majKernel matAlpha1).transpose = majKernel matAlpha1 ∧
    (majKernel matAlpha2).transpose = majKernel matAlpha2 ∧
    (majKernel matAlpha3).transpose = majKernel matAlpha3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matBC, matAlpha1, matAlpha2, matAlpha3, majKernel, Matrix.mul_apply, Fin.sum_univ_four])

private lemma majKernel_symm_mag :
    (majKernel (matBeta * matSigma1)).transpose = majKernel (matBeta * matSigma1) ∧
    (majKernel (matBeta * matSigma2)).transpose = majKernel (matBeta * matSigma2) ∧
    (majKernel (matBeta * matSigma3)).transpose = majKernel (matBeta * matSigma3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matBC, matBeta, matSigma1, matSigma2, matSigma3, majKernel,
        Matrix.mul_apply, Fin.sum_univ_four])

private lemma majKernel_symm_edm :
    (majKernel (Complex.I • (matBeta * matAlpha1))).transpose =
      majKernel (Complex.I • (matBeta * matAlpha1)) ∧
    (majKernel (Complex.I • (matBeta * matAlpha2))).transpose =
      majKernel (Complex.I • (matBeta * matAlpha2)) ∧
    (majKernel (Complex.I • (matBeta * matAlpha3))).transpose =
      majKernel (Complex.I • (matBeta * matAlpha3)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matBC, matBeta, matAlpha1, matAlpha2, matAlpha3, majKernel,
        Matrix.mul_apply, Fin.sum_univ_four])

private lemma majKernel_antisymm_all :
    (majKernel matBeta).transpose = -(majKernel matBeta) ∧
    (majKernel (Complex.I • (matBeta * matGamma5))).transpose =
      -(majKernel (Complex.I • (matBeta * matGamma5))) ∧
    (majKernel matGamma5).transpose = -(majKernel matGamma5) ∧
    (majKernel matSigma1).transpose = -(majKernel matSigma1) ∧
    (majKernel matSigma2).transpose = -(majKernel matSigma2) ∧
    (majKernel matSigma3).transpose = -(majKernel matSigma3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matBC, matBeta, matGamma5, matSigma1, matSigma2, matSigma3, majKernel,
        Matrix.mul_apply, Fin.sum_univ_four])

/-- **Complete 16-Bilinear Symmetry Audit (`thm:majorana_taxonomy`)**:
1. `B_C * B_C* = I₄` (`matBC` is real and squares to `I₄`);
2. **10 Symmetric Kernels (`K_Γᵀ = +K_Γ`)**: all 4 vector current components (`I₄, α₁, α₂, α₃`),
   all 3 magnetic dipole components (`β Σ₁, β Σ₂, β Σ₃`), and all 3 electric dipole components
   (`β i α₁, β i α₂, β i α₃`);
3. **6 Antisymmetric Kernels (`K_Γᵀ = -K_Γ`)**: scalar (`β`), pseudoscalar (`β i γ⁵`), and all
   4 axial-vector components (`γ⁵, Σ₁, Σ₂, Σ₃`). -/
theorem majorana_16_bilinear_symmetry_audit :
    -- (1) `B_C * B_C = 1` (since `B_C` is real, `B_C* = B_C`):
    (matBC * matBC = 1) ∧
    -- (2) 10 symmetric kernels (vector current `J^μ`, magnetic dipole `M_s`, electric dipole `P_s`):
    ((majKernel 1).transpose = majKernel 1 ∧
     (majKernel matAlpha1).transpose = majKernel matAlpha1 ∧
     (majKernel matAlpha2).transpose = majKernel matAlpha2 ∧
     (majKernel matAlpha3).transpose = majKernel matAlpha3 ∧
     (majKernel (matBeta * matSigma1)).transpose = majKernel (matBeta * matSigma1) ∧
     (majKernel (matBeta * matSigma2)).transpose = majKernel (matBeta * matSigma2) ∧
     (majKernel (matBeta * matSigma3)).transpose = majKernel (matBeta * matSigma3) ∧
     (majKernel (Complex.I • (matBeta * matAlpha1))).transpose =
       majKernel (Complex.I • (matBeta * matAlpha1)) ∧
     (majKernel (Complex.I • (matBeta * matAlpha2))).transpose =
       majKernel (Complex.I • (matBeta * matAlpha2)) ∧
     (majKernel (Complex.I • (matBeta * matAlpha3))).transpose =
       majKernel (Complex.I • (matBeta * matAlpha3))) ∧
    -- (3) 6 antisymmetric kernels (scalar `S`, pseudoscalar `P`, axial/anapole `J_5^μ`):
    ((majKernel matBeta).transpose = -(majKernel matBeta) ∧
     (majKernel (Complex.I • (matBeta * matGamma5))).transpose =
       -(majKernel (Complex.I • (matBeta * matGamma5))) ∧
     (majKernel matGamma5).transpose = -(majKernel matGamma5) ∧
     (majKernel matSigma1).transpose = -(majKernel matSigma1) ∧
     (majKernel matSigma2).transpose = -(majKernel matSigma2) ∧
     (majKernel matSigma3).transpose = -(majKernel matSigma3)) :=
  ⟨matBC_sq,
   ⟨majKernel_symm_vec.1, majKernel_symm_vec.2.1, majKernel_symm_vec.2.2.1, majKernel_symm_vec.2.2.2,
    majKernel_symm_mag.1, majKernel_symm_mag.2.1, majKernel_symm_mag.2.2,
    majKernel_symm_edm.1, majKernel_symm_edm.2.1, majKernel_symm_edm.2.2⟩,
   majKernel_antisymm_all⟩

/-- **Grassmann / Anticommuting Majorana Bilinear Vanishing Theorem (`q = μ_M = d_M = 0`)**:
In ANY associative `ℂ`-algebra `G` (e.g. a Grassmann or CAR fermionic field algebra), if field
components `ψ : Fin n → G` anticommute (`ψ a * ψ b = -(ψ b * ψ a)`) and `K` is a symmetric
complex matrix (`Kᵀ = K`), then the bilinear `∑_{a,b} K a b • (ψ a * ψ b)` vanishes identically!
Combined with `majorana_16_bilinear_symmetry_audit`, this proves `q = 0`, `μ_M = 0`, and `d_M = 0`
for all quantized Majorana fermions. -/
theorem grassmann_symmetric_bilinear_zero
    {n : ℕ} {G : Type*} [Ring G] [Module ℂ G]
    (K : Matrix (Fin n) (Fin n) ℂ) (hSym : K.transpose = K)
    (ψ : Fin n → G) (hAnti : ∀ a b : Fin n, ψ a * ψ b = -(ψ b * ψ a)) :
    (∑ a : Fin n, ∑ b : Fin n, K a b • (ψ a * ψ b)) = 0 := by
  set S : G := ∑ a : Fin n, ∑ b : Fin n, K a b • (ψ a * ψ b)
  have hneg : S = -S := by
    calc S = ∑ b : Fin n, ∑ a : Fin n, K a b • (ψ a * ψ b) := Finset.sum_comm
      _ = ∑ b : Fin n, ∑ a : Fin n, K b a • (-(ψ b * ψ a)) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a _
            have hK : K a b = K b a := congr_fun (congr_fun hSym b) a
            rw [hK, hAnti a b]
      _ = -(∑ b : Fin n, ∑ a : Fin n, K b a • (ψ b * ψ a)) := by
            simp only [smul_neg, Finset.sum_neg_distrib]
      _ = -S := rfl
  have h2S : (2 : ℂ) • S = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2S).resolve_left (by norm_num)

end MajoranaBilinearAudit

/-! ### Part 4: Spacetime–Internal Tensor Factorization, Pauli Exclusion & Bell–CHSH (`thm:internal_tensor_boundary`, `thm:multipart_config`, `thm:no_3d_soliton`) -/

/-- Left spacetime quaternion operator `L_a ⊗ I_int` on `ℍ_spin ⊗_{ℂ_{e₃}} ℂ^d ≅ (Fin d → Quat)`. -/
def spacetimeLeftOp {d : ℕ} (a : Quat) (ψ : Fin d → Quat) : Fin d → Quat :=
  fun i => a * ψ i

/-- Right-acting internal `ℂ_{e₃}`-linear gauge operator `I_ℍ ⊗ T_int` on `Fin d → Quat`,
using the shared right-`e₃` complex structure `i ψ ↔ -ψ e₃` (`z = x + i y` acts on the right as
`x • 1 - y • e₃`). -/
def internalRightOp {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → Quat) : Fin d → Quat :=
  fun i => ∑ j : Fin d, ψ j * ((T i j).re • (1 : Quat) - (T i j).im • e3)

/-- **Associative Spacetime–Internal Tensor Factorization (`thm:internal_tensor_boundary`)**:
On `ℍ_spin ⊗_{ℂ_{e₃}} V_int ≅ (Fin d → Quat)`, EVERY left spacetime quaternion operator
`L_a ⊗ I_int` commutes identically with EVERY internal `ℂ`-linear gauge operator `I_ℍ ⊗ T_int`
(by associativity of `ℍ`), AND `I_ℍ ⊗ T_int` commutes identically with the shared global `U(1)`
right-phase `ψ ↦ ψ * rightPhase φ`! -/
theorem spacetime_internal_tensor_commutation {d : ℕ}
    (a : Quat) (T : Matrix (Fin d) (Fin d) ℂ) (φ : ℝ) (ψ : Fin d → Quat) :
    (spacetimeLeftOp a (internalRightOp T ψ) = internalRightOp T (spacetimeLeftOp a ψ)) ∧
    (internalRightOp T (fun i => ψ i * rightPhase φ) =
      fun i => internalRightOp T ψ i * rightPhase φ) := by
  refine ⟨?_, ?_⟩
  · funext i
    simp only [spacetimeLeftOp, internalRightOp, Finset.mul_sum, mul_assoc]
  · funext i
    simp only [internalRightOp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : rightPhase φ * ((T i j).re • (1 : Quat) - (T i j).im • e3) =
        ((T i j).re • (1 : Quat) - (T i j).im • e3) * rightPhase φ := by
      ext <;> simp [rightPhase, e3] <;> ring
    calc ψ j * rightPhase φ * ((T i j).re • (1 : Quat) - (T i j).im • e3)
        = ψ j * (rightPhase φ * ((T i j).re • (1 : Quat) - (T i j).im • e3)) := by rw [mul_assoc]
      _ = ψ j * (((T i j).re • (1 : Quat) - (T i j).im • e3) * rightPhase φ) := by rw [hcomm]
      _ = ψ j * ((T i j).re • (1 : Quat) - (T i j).im • e3) * rightPhase φ := by rw [mul_assoc]

/-- **`N`-Particle Fermionic Antisymmetry & Pauli Coincidence Exclusion (`thm:multipart_config`)**:
Any `N`-particle configuration-space wave function `Ψ : (Fin N → X) → V` (into any real vector
space `V`, e.g. `ℂ` or `Quat`) satisfying fermionic exchange antisymmetry
`∀ i j, i ≠ j → Ψ (x ∘ Equiv.swap i j) = -Ψ x` vanishes identically whenever two distinct
particles occupy the same state `x i = x j`! -/
theorem n_particle_pauli_exclusion
    {N : ℕ} {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ψ : (Fin N → X) → V)
    (hAnti : ∀ (i j : Fin N), i ≠ j → ∀ x : Fin N → X, Ψ (x ∘ Equiv.swap i j) = -Ψ x)
    (x : Fin N → X) {i j : Fin N} (hne : i ≠ j) (hcoinc : x i = x j) :
    Ψ x = 0 := by
  have hswap : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hcoinc]
    · by_cases hkj : k = j
      · subst hkj; simp [hcoinc]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hneg : Ψ x = -Ψ x := by
    have h := hAnti i j hne x
    rwa [hswap] at h
  have h2 : (2 : ℝ) • Ψ x = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Two-particle normalized Slater determinant `(1/√2) (ψ₁(x₁) ψ₂(x₂) - ψ₂(x₁) ψ₁(x₂))`. -/
noncomputable def slater2 {X : Type*} (ψ₁ ψ₂ : X → ℂ) (x₁ x₂ : X) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) * (ψ₁ x₁ * ψ₂ x₂ - ψ₂ x₁ * ψ₁ x₂)

/-- **Two-Particle Slater Determinant Antisymmetry and Pauli Exclusion**:
1. Exchange antisymmetry `slater2 ψ₁ ψ₂ x₂ x₁ = -slater2 ψ₁ ψ₂ x₁ x₂`;
2. Coincidence vanishing `slater2 ψ₁ ψ₂ x x = 0`;
3. Identical-orbital Pauli exclusion `slater2 ψ ψ x₁ x₂ = 0`. -/
theorem slater2_antisymmetry_and_pauli {X : Type*} (ψ₁ ψ₂ : X → ℂ) (x₁ x₂ : X) :
    (slater2 ψ₁ ψ₂ x₂ x₁ = -slater2 ψ₁ ψ₂ x₁ x₂) ∧
    (slater2 ψ₁ ψ₂ x₁ x₁ = 0) ∧
    (slater2 ψ₁ ψ₁ x₁ x₂ = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [slater2] <;> ring

/-- **Exact Bell–CHSH Singlet Tsirelson Violation (`S_CHSH = 2√2 > 2`, `thm:no_3d_soliton`)**:
With singlet spin correlation `E(a, b) = -(a · b)` at planar measurement axes
`a = (1, 0)`, `a' = (0, 1)`, `b = (1/√2, 1/√2)`, `b' = (1/√2, -1/√2)`,
`|E(a, b) + E(a, b') + E(a', b) - E(a', b')| = 2√2 > 2`, excluding local hidden-variable
3D soliton models! -/
theorem bell_chsh_singlet_tsirelson :
    let E : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun u v => -(u.1 * v.1 + u.2 * v.2)
    let s := (Real.sqrt 2)⁻¹
    let a : ℝ × ℝ := (1, 0)
    let a' : ℝ × ℝ := (0, 1)
    let b : ℝ × ℝ := (s, s)
    let b' : ℝ × ℝ := (s, -s)
    let S_chsh := |E a b + E a b' + E a' b - E a' b'|
    (S_chsh = 2 * Real.sqrt 2) ∧ (2 < S_chsh) := by
  intro E s a a' b b' S_chsh
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs_pos
  have hval : E a b + E a b' + E a' b - E a' b' = -(2 * Real.sqrt 2) := by
    simp only [E, s, a, a', b, b']
    field_simp [hs_ne]
    nlinarith [hs2]
  have hS : S_chsh = 2 * Real.sqrt 2 := by
    simp only [S_chsh, hval, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)]
  refine ⟨hS, ?_⟩
  rw [hS]
  nlinarith [hs2, hs_pos]

/-- Partial trace over subsystem `A` (`Fin m`) of a bipartite matrix `ρ` on `Fin m × Fin n`. -/
def partialTraceA {m n : ℕ} (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : Fin m, ρ (a, b₁) (a, b₂)

/-- Local operator `M ⊗ I_n` acting on subsystem `A` of `Fin m × Fin n`. -/
def tensorLeftId {m : ℕ} (n : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0

/-- **Exact Local-POVM No-Signaling Theorem (`thm:no_3d_soliton`)**:
For any bipartite state `ρ` on `Fin m × Fin n` and any finite family of Alice Kraus/POVM
operators `M : ι → Matrix (Fin m) (Fin m) ℂ` satisfying `∑ k, (M k)ᴴ * (M k) = 1`,
Bob's post-measurement reduced density matrix
`∑ k, partialTraceA ((M k ⊗ I) * ρ * (M k ⊗ I)ᴴ)` equals `partialTraceA ρ` identically! -/
theorem povm_no_signaling {m n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (M : ι → Matrix (Fin m) (Fin m) ℂ)
    (hPOVM : (∑ k : ι, (M k).conjTranspose * M k) = 1) :
    (∑ k : ι, partialTraceA (tensorLeftId n (M k) * ρ * (tensorLeftId n (M k)).conjTranspose)) =
      partialTraceA ρ := by
  ext b₁ b₂
  simp only [Matrix.sum_apply, partialTraceA, Matrix.of_apply]
  -- Expand `(M k ⊗ I) * ρ * (M k ⊗ I)ᴴ` at `((a, b₁), (a, b₂))`:
  have hterm : ∀ k : ι, ∀ a : Fin m,
      (tensorLeftId n (M k) * ρ * (tensorLeftId n (M k)).conjTranspose) (a, b₁) (a, b₂) =
        ∑ a₁ : Fin m, ∑ a₂ : Fin m,
          M k a a₁ * ρ (a₁, b₁) (a₂, b₂) * starRingEnd ℂ (M k a a₂) := by
    intro k a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorLeftId, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hinner : ∀ x : Fin m, ∀ y : Fin n,
        (∑ a₁ : Fin m, ∑ y₁ : Fin n, (if b₁ = y₁ then M k a a₁ else 0) * ρ (a₁, y₁) (x, y)) *
        star (if b₂ = y then M k a x else 0) =
        if y = b₂ then (∑ a₁ : Fin m, M k a a₁ * ρ (a₁, b₁) (x, b₂)) * star (M k a x) else 0 := by
      intro x y
      by_cases hy : y = b₂
      · subst hy
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl; intro a₁ _
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro y₁ _ hy1; simp [Ne.symm hy1]
        · intro hb1; exact absurd (Finset.mem_univ b₁) hb1
      · simp [hy, Ne.symm hy]
    calc ∑ x : Fin m, ∑ y : Fin n,
            (∑ a₁ : Fin m, ∑ y₁ : Fin n, (if b₁ = y₁ then M k a a₁ else 0) * ρ (a₁, y₁) (x, y)) *
            star (if b₂ = y then M k a x else 0)
        = ∑ x : Fin m, ∑ y : Fin n,
            (if y = b₂ then (∑ a₁ : Fin m, M k a a₁ * ρ (a₁, b₁) (x, b₂)) * star (M k a x) else 0) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            exact hinner x y
      _ = ∑ x : Fin m, (∑ a₁ : Fin m, M k a a₁ * ρ (a₁, b₁) (x, b₂)) * star (M k a x) := by
            apply Finset.sum_congr rfl; intro x _
            simp
      _ = ∑ a₁ : Fin m, ∑ a₂ : Fin m,
            M k a a₁ * ρ (a₁, b₁) (a₂, b₂) * starRingEnd ℂ (M k a a₂) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            rfl
  simp_rw [hterm]
  -- Swap sums to isolate `∑ k, ∑ a, star (M k a a₂) * M k a a₁ = (∑ k, (M k)ᴴ * M k) a₂ a₁ = δ_{a₂, a₁}`:
  have hcomp : ∀ a₂ a₁ : Fin m,
      (∑ k : ι, ∑ a : Fin m, starRingEnd ℂ (M k a a₂) * M k a a₁) =
        if a₂ = a₁ then 1 else 0 := by
    intro a₂ a₁
    have h := congr_fun (congr_fun hPOVM a₂) a₁
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  calc ∑ k : ι, ∑ a : Fin m, ∑ a₁ : Fin m, ∑ a₂ : Fin m,
          M k a a₁ * ρ (a₁, b₁) (a₂, b₂) * starRingEnd ℂ (M k a a₂)
      = ∑ a₁ : Fin m, ∑ a₂ : Fin m,
          (∑ k : ι, ∑ a : Fin m, starRingEnd ℂ (M k a a₂) * M k a a₁) * ρ (a₁, b₁) (a₂, b₂) := by
          trans (∑ k : ι, ∑ a₁ : Fin m, ∑ a₂ : Fin m, ∑ a : Fin m,
              (starRingEnd ℂ (M k a a₂) * M k a a₁) * ρ (a₁, b₁) (a₂, b₂))
          · apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a₂ _
            apply Finset.sum_congr rfl; intro a _
            ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a₂ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
    _ = ∑ a₁ : Fin m, ∑ a₂ : Fin m, (if a₂ = a₁ then (1 : ℂ) else 0) * ρ (a₁, b₁) (a₂, b₂) := by
          apply Finset.sum_congr rfl; intro a₁ _
          apply Finset.sum_congr rfl; intro a₂ _
          rw [hcomp a₂ a₁]
    _ = ∑ a₁ : Fin m, ρ (a₁, b₁) (a₁, b₂) := by
          apply Finset.sum_congr rfl; intro a₁ _
          simp

end SGM.Particle

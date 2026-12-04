import SGM.Horizons.GaussAndRelay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finite-Patch Raychaudhuri Control, Fixed-Volume MVEH Equilibrium & Hubble-Sphere Horizon Bridge
(`papers/sgm_horizons.tex` — `thm:finite_patch_clausius`, `thm:mveh_causal_diamond`,
`thm:hubble_horizon_identities`, `thm:dual_uv_ir_holder`, `prop:conditional_em_bridge`)

Formalizes Sections III and IV of `papers/sgm_horizons.tex`:
1. **Constant-Ricci Null Raychaudhuri Benchmark & Finite-Patch Clausius Mismatch
   (`thm:finite_patch_clausius`, `eq:raychaudhuri_exact_benchmark`, `eq:finite_patch_mismatch`)**:
   - Genuine `HasDerivAt` proof that `θ(lam) = 2 b tan(b (lam0 - lam))` satisfies the nonlinear null
     Raychaudhuri ODE `θ'(lam) = -(1/2) θ(lam)² - 2 b²` with terminal equilibrium `θ(lam0) = 0`.
   - Genuine `HasDerivAt` proof that `A(lam) = A₀ cos²(b (lam0 - lam))` satisfies
     `A'(lam) = θ(lam) A(lam)` with exact finite-patch area ratios
     `(A(lam0) - A(0)) / A(lam0) = sin²(b lam0)` and `(A(lam0) - A(0)) / A(0) = tan²(b lam0)`.
   - Exact `ℏ` and `k_B` cancellation in `T_U δS = (a c² / (8π G)) δA` and normalized Clausius
     mismatch identity.
2. **Fixed-Volume `S³` Geodesic-Ball MVEH Area Deficit & Quadruple Cancellation
   (`thm:mveh_causal_diamond`, `eq:mveh_area_deficit`, `eq:cft_modular_ball`,
   `eq:mveh_timelike_einstein`)**:
   - Fixed-volume geodesic radius shift `δℓ = (ℓ³ / 90) δ(⁽³⁾R)` and exact area deficit
     `δA|_V = -(2π / 15) ℓ⁴ δ(⁽³⁾R) = -(4π / 15) ℓ⁴ (G_uu - lam_MS)`.
   - Genuine `HasDerivAt` FTC evaluation of the CFT modular ball integral
     `∫₀^ℓ ((ℓ² - r²) / (2ℓ)) 4π r² dr = (4π / 15) ℓ⁴`.
   - Exact quadruple cancellation of `(k_B, ℏ, ℓ⁴, 4π / 15)` into
     `G_uu - lam_MS = (8π G / c⁴) T_uu`, plus symmetric `4 × 4` unit-timelike tensor determination.
3. **Seven Parameter-Free Hubble-Sphere & Minimal-Kugelblitz-to-Hubble Identities
   (`thm:hubble_horizon_identities`, `eq:hubble_dual_sat`--`eq:uP_rho_c_cells`)**:
   - `R_s(M_H) = R_H`, `u(R_H) = 1`, `T_GH S_min = ℏ H`, `A(R_H) / A_min = S_BH / S_min =
     M_H c² / (ℏ H) = (1/2)(R_H / ℓ_P)²`, `M_H c² H = S_BH T_GH H = c⁵ / (2 G) = L_P / 2`,
     `2π G ρ_c R_H² / c² = 3/4`, Ng--Margolus--Levitin invariants
     `ν_max² / N_BH = ln 2 / (π³ t_P²)` and `(S_BH / k_B) / N_ops(R, R/c) = π²`, and per-nat mass
     `ƛ_C(m_nat) = 2π R_H` with `(S_BH / k_B) m_nat = M_H`.
4. **Dual Holographic UV--IR Laws, Wigner--Salecker Floor, Multi-Scale Hölder Subadditivity &
   Conditional EM Bridge (`thm:dual_uv_ir_holder`, `prop:conditional_em_bridge`)**:
   - Holographic bridge cubic laws, Wigner--Salecker + Schwarzschild mass cancellation
     `dR_QM² ≥ 2 ℏ R / (m c) ∧ dR_GR ≥ 2 G m / c² ⟹ dR³ ≥ 4 ℓ_P² R`, `π`-free CKN entropy ceiling,
     finite-sum `(4, 4/3)` Hölder subadditivity `∑ V_j^{1/4} E_j^{3/4} ≤ (∑ V_j)^{1/4} (∑ E_j)^{3/4}`
     and `∑ M_j² ≤ (∑ M_j)²` over `Finset`, and conditional EM bridge closure.
-/

namespace SGM.Horizons

/-! ### Part 1: Constant-Ricci Null Raychaudhuri ODE & Finite-Patch Clausius Identity -/

/-- Exact constant-Ricci null Raychaudhuri expansion `θ(lam) = 2 b tan(b (lam0 - lam))`
(`eq:raychaudhuri_exact_benchmark`). -/
noncomputable def raychaudhuriExpansion (b lam0 lam : ℝ) : ℝ :=
  2 * b * Real.tan (b * (lam0 - lam))

/-- Exact constant-Ricci null cross-sectional area `A(lam) = A₀ cos²(b (lam0 - lam))`
(`eq:raychaudhuri_exact_benchmark`). -/
noncomputable def raychaudhuriArea (A0 b lam0 lam : ℝ) : ℝ :=
  A0 * (Real.cos (b * (lam0 - lam))) ^ 2

/-- Unruh temperature `T_U = ℏ a / (2π k_B c)`. -/
noncomputable def unruhTemp (ℏ c kB a : ℝ) : ℝ :=
  ℏ * a / (2 * Real.pi * kB * c)

/-- Helper: derivative of `Real.tan` wherever `Real.cos x ≠ 0`. -/
lemma hasDerivAt_tan_of_cos_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 / (Real.cos x) ^ 2) x := by
  have h_div : HasDerivAt (fun y => Real.sin y / Real.cos y)
      ((Real.cos x * Real.cos x - Real.sin x * -Real.sin x) / (Real.cos x) ^ 2) x :=
    (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcos
  have h_eq : (fun y => Real.sin y / Real.cos y) = Real.tan := by
    funext y
    exact (Real.tan_eq_sin_div_cos y).symm
  rw [h_eq] at h_div
  refine h_div.congr_deriv ?_
  have h_sc : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  field_simp
  linear_combination h_sc

/-- **Exact Constant-Ricci Nonlinear Null Raychaudhuri ODE (`thm:finite_patch_clausius`(ii),
`eq:raychaudhuri_exact_benchmark`)**:
Whenever `|b (lam0 - lam)| < π/2`, `θ(lam) = 2 b tan(b (lam0 - lam))` satisfies
`θ'(lam) = -(1/2) θ(lam)² - 2 b²` with terminal equilibrium `θ(lam0) = 0`. -/
theorem hasDerivAt_raychaudhuriExpansion_ode {b lam0 lam : ℝ}
    (hlo : -(Real.pi / 2) < b * (lam0 - lam))
    (hhi : b * (lam0 - lam) < Real.pi / 2) :
    HasDerivAt (raychaudhuriExpansion b lam0)
        (-(1 / 2) * (raychaudhuriExpansion b lam0 lam) ^ 2 - 2 * b ^ 2) lam ∧
      raychaudhuriExpansion b lam0 lam0 = 0 := by
  have hcos_pos : 0 < Real.cos (b * (lam0 - lam)) := Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
  have hcos0 : Real.cos (b * (lam0 - lam)) ≠ 0 := hcos_pos.ne'
  have h_arg : HasDerivAt (fun s => b * (lam0 - s)) (-b) lam := by
    have hsub : HasDerivAt (fun s => lam0 - id s) (0 - 1) lam :=
      (hasDerivAt_const lam lam0).sub (hasDerivAt_id lam)
    exact (hsub.const_mul b).congr_deriv (by ring)
  have h_tan := (hasDerivAt_tan_of_cos_ne_zero hcos0).comp lam h_arg
  have h_mul := h_tan.const_mul (2 * b)
  refine ⟨?_, ?_⟩
  · unfold raychaudhuriExpansion
    refine h_mul.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have h_sc : Real.cos (b * (lam0 - lam)) ^ 2 + Real.sin (b * (lam0 - lam)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (b * (lam0 - lam))
    field_simp
    linear_combination b ^ 2 * h_sc
  · dsimp only [raychaudhuriExpansion]
    rw [sub_self, mul_zero, Real.tan_zero, mul_zero]

/-- **Exact Constant-Ricci Area Evolution & Finite-Patch Area Ratios
(`thm:finite_patch_clausius`(ii), `eq:raychaudhuri_exact_benchmark`)**:
`A(lam) = A₀ cos²(b (lam0 - lam))` satisfies `A'(lam) = θ(lam) A(lam)` and yields the exact
finite-patch fractional area changes `(A(lam0) - A(0)) / A(lam0) = sin²(b lam0)` and
`(A(lam0) - A(0)) / A(0) = tan²(b lam0)`. -/
theorem hasDerivAt_raychaudhuriArea_and_ratios {A0 b lam0 lam : ℝ}
    (hA0 : A0 ≠ 0)
    (hlo : -(Real.pi / 2) < b * (lam0 - lam))
    (hhi : b * (lam0 - lam) < Real.pi / 2)
    (hb0_lo : -(Real.pi / 2) < b * lam0)
    (hb0_hi : b * lam0 < Real.pi / 2) :
    HasDerivAt (raychaudhuriArea A0 b lam0)
        (raychaudhuriExpansion b lam0 lam * raychaudhuriArea A0 b lam0 lam) lam ∧
      (raychaudhuriArea A0 b lam0 lam0 - raychaudhuriArea A0 b lam0 0) /
          raychaudhuriArea A0 b lam0 lam0 = (Real.sin (b * lam0)) ^ 2 ∧
      (raychaudhuriArea A0 b lam0 lam0 - raychaudhuriArea A0 b lam0 0) /
          raychaudhuriArea A0 b lam0 0 = (Real.tan (b * lam0)) ^ 2 := by
  have hcos0 : Real.cos (b * (lam0 - lam)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  have hcos0_init : Real.cos (b * lam0) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨hb0_lo, hb0_hi⟩).ne'
  have h_arg : HasDerivAt (fun s => b * (lam0 - s)) (-b) lam := by
    have hsub : HasDerivAt (fun s => lam0 - id s) (0 - 1) lam :=
      (hasDerivAt_const lam lam0).sub (hasDerivAt_id lam)
    exact (hsub.const_mul b).congr_deriv (by ring)
  have h_cos := h_arg.cos
  have h_area := (h_cos.pow 2).const_mul A0
  refine ⟨?_, ?_, ?_⟩
  · unfold raychaudhuriArea raychaudhuriExpansion
    refine h_area.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  · dsimp only [raychaudhuriArea]
    rw [sub_self, mul_zero, Real.cos_zero, sub_zero]
    have h_sc : Real.cos (b * lam0) ^ 2 + Real.sin (b * lam0) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (b * lam0)
    field_simp
    linear_combination -h_sc
  · dsimp only [raychaudhuriArea]
    rw [sub_self, mul_zero, Real.cos_zero, sub_zero, Real.tan_eq_sin_div_cos]
    have h_sc : Real.cos (b * lam0) ^ 2 + Real.sin (b * lam0) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (b * lam0)
    field_simp
    linear_combination -h_sc

/-- **Leading Fubini Integral & Finite-Patch Clausius Mismatch Cancellation
(`thm:finite_patch_clausius`(i) & (iii), `eq:fubini_area_change`, `eq:finite_patch_mismatch`)**:
1. The primitive `s ↦ b² s²` differentiates to the affine-weighted integrand `s (2 b²)`.
2. `T_U δS = (a c² / (8π G)) δA` cancels `ℏ` and `k_B` identically.
3. Normalizing `T_U δS - δQ_in` by `(a c² / (16π G)) lam0² A_P` isolates `R_kk - (8π G / c⁴) T_kk`. -/
theorem fubini_leading_raychaudhuri_and_clausius_mismatch
    {ℏ G c kB a lam0 AP : ℝ} (b s dA R_kk T_kk : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB)
    (ha : a ≠ 0) (hlam0 : lam0 ≠ 0) (hAP : AP ≠ 0) :
    HasDerivAt (fun x => b ^ 2 * x ^ 2) (s * (2 * b ^ 2)) s ∧
      unruhTemp ℏ c kB a * (kB * SGM.Fields.holoCapacityDensity ℏ G c * dA) =
        (a * c ^ 2 / (8 * Real.pi * G)) * dA ∧
      ((a * c ^ 2 / (8 * Real.pi * G)) * (AP * (lam0 ^ 2 / 2 * R_kk)) -
          (a / c ^ 2) * (AP * (lam0 ^ 2 / 2 * T_kk))) /
          ((a * c ^ 2 / (16 * Real.pi * G)) * lam0 ^ 2 * AP) =
        R_kk - (8 * Real.pi * G / c ^ 4) * T_kk := by
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 s).const_mul (b ^ 2)).congr_deriv (by push_cast; ring)
  · dsimp only [unruhTemp, SGM.Fields.holoCapacityDensity, SGM.Fields.vacThroughput,
      SGM.Fields.planckLength]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · field_simp
    ring

/-! ### Part 2: Fixed-Volume `S³` Geodesic-Ball MVEH Area Deficit & Quadruple Cancellation -/

/-- Conformal modular ball integrand `((ℓ² - r²) / (2 ℓ)) (4π r²)` (`eq:cft_modular_ball`). -/
noncomputable def mvehModularIntegrand (ell r : ℝ) : ℝ :=
  ((ell ^ 2 - r ^ 2) / (2 * ell)) * (4 * Real.pi * r ^ 2)

/-- Exact polynomial primitive `(2π / ℓ) (ℓ² r³ / 3 - r⁵ / 5)` (`eq:modular_integral_eval`). -/
noncomputable def mvehModularPrimitive (ell r : ℝ) : ℝ :=
  (2 * Real.pi / ell) * (ell ^ 2 * r ^ 3 / 3 - r ^ 5 / 5)

/-- **Fixed-Volume Geodesic-Ball Radius Shift & Area Deficit (`thm:mveh_causal_diamond`(i),
`eq:mveh_area_deficit`, `eq:mveh_deficit_algebra`)**:
Enforcing `δV = 4π ℓ² δℓ - (4π / 90) ℓ⁵ δR₃ = 0` fixes `δℓ = (ℓ³ / 90) δR₃`, yielding
`δA|_V = -(2π / 15) ℓ⁴ δR₃ = -(4π / 15) ℓ⁴ (G_uu - lam_MS)` under `δR₃ = 2 (G_uu - lam_MS)`. -/
theorem mveh_fixed_volume_radius_shift_and_area_deficit {ell : ℝ} (d_ell dR3 G_uu lam_MS : ℝ)
    (hell : ell ≠ 0) :
    (4 * Real.pi * ell ^ 2 * d_ell - (4 * Real.pi / 90) * ell ^ 5 * dR3 = 0 ↔
        d_ell = (ell ^ 3 / 90) * dR3) ∧
      8 * Real.pi * ell * ((ell ^ 3 / 90) * dR3) - (4 * Real.pi / 18) * ell ^ 4 * dR3 =
        -(2 * Real.pi / 15) * ell ^ 4 * dR3 ∧
      -(2 * Real.pi / 15) * ell ^ 4 * (2 * (G_uu - lam_MS)) =
        -(4 * Real.pi / 15) * ell ^ 4 * (G_uu - lam_MS) := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, by ring, by ring⟩
  constructor <;> intro h
  · apply mul_left_cancel₀ (show 4 * Real.pi * ell ^ 2 ≠ 0 by positivity)
    linear_combination h
  · rw [h]
    ring

/-- **Exact FTC Evaluation of the CFT Modular Ball Integral (`thm:mveh_causal_diamond`(ii),
`eq:cft_modular_ball`, `eq:modular_integral_eval`)**:
`mvehModularPrimitive ell` has derivative `mvehModularIntegrand ell r` at every `r : ℝ` and
evaluates on `[0, ℓ]` to `(4π / 15) ℓ⁴`. -/
theorem hasDerivAt_mvehModularPrimitive_and_eval {ell : ℝ} (hell : ell ≠ 0) :
    (∀ r : ℝ, HasDerivAt (mvehModularPrimitive ell) (mvehModularIntegrand ell r) r) ∧
      mvehModularPrimitive ell ell - mvehModularPrimitive ell 0 =
        (4 * Real.pi / 15) * ell ^ 4 := by
  refine ⟨?_, ?_⟩
  · intro r
    unfold mvehModularPrimitive mvehModularIntegrand
    have h1 : HasDerivAt (fun x : ℝ => ell ^ 2 * x ^ 3 / 3) (ell ^ 2 * r ^ 2) r :=
      (((hasDerivAt_pow 3 r).const_mul (ell ^ 2)).div_const 3).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (r ^ 4) r :=
      ((hasDerivAt_pow 5 r).div_const 5).congr_deriv (by push_cast; ring)
    have hsub : HasDerivAt (fun x : ℝ => ell ^ 2 * x ^ 3 / 3 - x ^ 5 / 5)
        (ell ^ 2 * r ^ 2 - r ^ 4) r := h1.sub h2
    exact (hsub.const_mul (2 * Real.pi / ell)).congr_deriv (by field_simp; ring)
  · dsimp only [mvehModularPrimitive]
    field_simp
    ring

/-- **Exact Quadruple Cancellation in Causal-Diamond Entanglement Equilibrium
(`thm:mveh_causal_diamond`(ii), `eq:mveh_cancel_display`, `eq:mveh_timelike_einstein`)**:
Imposing `δS_UV + δS_IR = 0` cancels `(k_B, ℏ, ℓ⁴, 4π / 15)` identically and yields
`G_uu - lam_MS = (8π G / c⁴) T_uu`. -/
theorem mveh_quadruple_cancellation_einstein {ℏ G c kB ell : ℝ} (G_uu lam_MS T_uu : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hell : 0 < ell) :
    -(kB / (4 * (SGM.Fields.planckLength ℏ G c) ^ 2)) *
        ((4 * Real.pi / 15) * ell ^ 4 * (G_uu - lam_MS)) +
        (2 * Real.pi * kB / (ℏ * c)) * ((4 * Real.pi / 15) * ell ^ 4) * T_uu = 0 ↔
      G_uu - lam_MS = (8 * Real.pi * G / c ^ 4) * T_uu := by
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  rw [hlP_sq]
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hell0 : ell ≠ 0 := hell.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_fac_pos : 0 < kB * Real.pi * ell ^ 4 * c ^ 3 / (15 * ℏ * G) := by positivity
  have h_fac0 : kB * Real.pi * ell ^ 4 * c ^ 3 / (15 * ℏ * G) ≠ 0 := h_fac_pos.ne'
  have h_lhs_eq :
      -(kB / (4 * (ℏ * G / c ^ 3))) * ((4 * Real.pi / 15) * ell ^ 4 * (G_uu - lam_MS)) +
          (2 * Real.pi * kB / (ℏ * c)) * ((4 * Real.pi / 15) * ell ^ 4) * T_uu =
        -(kB * Real.pi * ell ^ 4 * c ^ 3 / (15 * ℏ * G)) *
          ((G_uu - lam_MS) - (8 * Real.pi * G / c ^ 4) * T_uu) := by
    field_simp
    ring
  rw [h_lhs_eq, neg_mul, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro (hbad | hgood)
    · exact False.elim (h_fac0 hbad)
    · linarith
  · intro hgood
    exact Or.inr (by linarith)

/-- **Unit-Timelike Determination of Symmetric `4 × 4` Tensors (`thm:mveh_causal_diamond`(ii))**:
If a symmetric `4 × 4` real matrix `M` satisfies `M_{μν} u^μ u^ν = 0` on every `(-,+,+,+)` unit
timelike vector `-(u₀)² + u₁² + u₂² + u₃² = -1`, then `M = 0` identically. -/
theorem unit_timelike_symmetric_tensor_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hSymm : M.IsSymm)
    (hZero : ∀ u : Fin 4 → ℝ,
      -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = -1 →
      (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * u ν) = 0) :
    M = 0 := by
  have h_exp : ∀ u : Fin 4 → ℝ,
      (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * u ν) =
        M 0 0 * (u 0) ^ 2 + M 1 1 * (u 1) ^ 2 + M 2 2 * (u 2) ^ 2 + M 3 3 * (u 3) ^ 2 +
        2 * M 0 1 * u 0 * u 1 + 2 * M 0 2 * u 0 * u 2 + 2 * M 0 3 * u 0 * u 3 +
        2 * M 1 2 * u 1 * u 2 + 2 * M 1 3 * u 1 * u 3 + 2 * M 2 3 * u 2 * u 3 := by
    intro u
    simp only [Fin.sum_univ_four]
    have s10 : M 1 0 = M 0 1 := hSymm.apply 0 1
    have s20 : M 2 0 = M 0 2 := hSymm.apply 0 2
    have s30 : M 3 0 = M 0 3 := hSymm.apply 0 3
    have s21 : M 2 1 = M 1 2 := hSymm.apply 1 2
    have s31 : M 3 1 = M 1 3 := hSymm.apply 1 3
    have s32 : M 3 2 = M 2 3 := hSymm.apply 2 3
    rw [s10, s20, s30, s21, s31, s32]
    ring
  have eval_zero : ∀ u0 u1 u2 u3 : ℝ, -u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = -1 →
      M 0 0 * u0 ^ 2 + M 1 1 * u1 ^ 2 + M 2 2 * u2 ^ 2 + M 3 3 * u3 ^ 2 +
        2 * M 0 1 * u0 * u1 + 2 * M 0 2 * u0 * u2 + 2 * M 0 3 * u0 * u3 +
        2 * M 1 2 * u1 * u2 + 2 * M 1 3 * u1 * u3 + 2 * M 2 3 * u2 * u3 = 0 := by
    intro u0 u1 u2 u3 hu
    have h := hZero ![u0, u1, u2, u3] (by simpa using hu)
    rw [h_exp] at h
    simpa using h
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have m00 : M 0 0 = 0 := by
    have e := eval_zero 1 0 0 0 (by norm_num)
    linarith
  have m1 : M 1 1 = 0 ∧ M 0 1 = 0 := by
    have ep := eval_zero (Real.sqrt 2) 1 0 0 (by linear_combination -hsq2)
    have em := eval_zero (Real.sqrt 2) (-1) 0 0 (by linear_combination -hsq2)
    rw [m00] at ep em
    have hm11 : M 1 1 = 0 := by linarith
    rw [hm11] at ep
    have hm01 : M 0 1 = 0 := mul_left_cancel₀ (show 2 * Real.sqrt 2 ≠ 0 by positivity)
      (by linear_combination ep)
    exact ⟨hm11, hm01⟩
  have m2 : M 2 2 = 0 ∧ M 0 2 = 0 := by
    have ep := eval_zero (Real.sqrt 2) 0 1 0 (by linear_combination -hsq2)
    have em := eval_zero (Real.sqrt 2) 0 (-1) 0 (by linear_combination -hsq2)
    rw [m00] at ep em
    have hm22 : M 2 2 = 0 := by linarith
    rw [hm22] at ep
    have hm02 : M 0 2 = 0 := mul_left_cancel₀ (show 2 * Real.sqrt 2 ≠ 0 by positivity)
      (by linear_combination ep)
    exact ⟨hm22, hm02⟩
  have m3 : M 3 3 = 0 ∧ M 0 3 = 0 := by
    have ep := eval_zero (Real.sqrt 2) 0 0 1 (by linear_combination -hsq2)
    have em := eval_zero (Real.sqrt 2) 0 0 (-1) (by linear_combination -hsq2)
    rw [m00] at ep em
    have hm33 : M 3 3 = 0 := by linarith
    rw [hm33] at ep
    have hm03 : M 0 3 = 0 := mul_left_cancel₀ (show 2 * Real.sqrt 2 ≠ 0 by positivity)
      (by linear_combination ep)
    exact ⟨hm33, hm03⟩
  have m12 : M 1 2 = 0 := by
    have e := eval_zero (Real.sqrt 3) 1 1 0 (by linear_combination -hsq3)
    rw [m00, m1.1, m1.2, m2.1, m2.2] at e
    linarith
  have m13 : M 1 3 = 0 := by
    have e := eval_zero (Real.sqrt 3) 1 0 1 (by linear_combination -hsq3)
    rw [m00, m1.1, m1.2, m3.1, m3.2] at e
    linarith
  have m23 : M 2 3 = 0 := by
    have e := eval_zero (Real.sqrt 3) 0 1 1 (by linear_combination -hsq3)
    rw [m00, m2.1, m2.2, m3.1, m3.2] at e
    linarith
  ext i j
  (fin_cases i <;> fin_cases j) <;>
    [exact m00; exact m1.2; exact m2.2; exact m3.2;
     exact (hSymm.apply 0 1).trans m1.2; exact m1.1; exact m12; exact m13;
     exact (hSymm.apply 0 2).trans m2.2; exact (hSymm.apply 1 2).trans m12; exact m2.1; exact m23;
     exact (hSymm.apply 0 3).trans m3.2; exact (hSymm.apply 1 3).trans m13;
     exact (hSymm.apply 2 3).trans m23; exact m3.1]

/-! ### Part 3: Hubble-Sphere Horizon Thermodynamics & Kugelblitz-to-Hubble Bridge -/

/-- Apparent Hubble radius `R_H = c / H`. -/
noncomputable def hubbleRadius (c H : ℝ) : ℝ :=
  c / H

/-- Spatially flat Friedmann critical mass density `ρ_c = 3 H² / (8π G)`. -/
noncomputable def criticalDensity (G H : ℝ) : ℝ :=
  3 * H ^ 2 / (8 * Real.pi * G)

/-- Apparent Hubble sphere volume `V_H = (4π / 3) R_H³`. -/
noncomputable def hubbleVolume (c H : ℝ) : ℝ :=
  (4 / 3) * Real.pi * (hubbleRadius c H) ^ 3

/-- Enclosed Hubble mass `M_H = ρ_c V_H`. -/
noncomputable def hubbleMass (G c H : ℝ) : ℝ :=
  criticalDensity G H * hubbleVolume c H

/-- Assigned instantaneous Hubble temperature `T_GH = ℏ H / (2π k_B)` (Gibbons--Hawking in de Sitter). -/
noncomputable def gibbonsHawkingTemp (ℏ kB H : ℝ) : ℝ :=
  ℏ * H / (2 * Real.pi * kB)

/-- Bekenstein--Hawking horizon entropy `S_BH(R) = k_B π R² / ℓ_P²`. -/
noncomputable def bhEntropy (ℏ G c kB R : ℝ) : ℝ :=
  kB * Real.pi * R ^ 2 / (SGM.Fields.planckLength ℏ G c) ^ 2

/-- Bekenstein--Hawking horizon capacity in bits `N_BH(R) = π R² / (ℓ_P² ln 2)`. -/
noncomputable def bhBits (ℏ G c R : ℝ) : ℝ :=
  Real.pi * R ^ 2 / ((SGM.Fields.planckLength ℏ G c) ^ 2 * Real.log 2)

/-- Margolus--Levitin maximum orthogonal-transition rate `ν_max(R) = 2 E_BH(R) / (π ℏ)`
for `E_BH(R) = R c⁴ / (2 G)` (`eq:ng_ml_horizon_refresh`). -/
noncomputable def mlMaxRate (ℏ G c R : ℝ) : ℝ :=
  2 * (R * c ^ 4 / (2 * G)) / (Real.pi * ℏ)

/-- One-light-crossing Margolus--Levitin operation count `N_ops(R, R/c) = ν_max(R) (R / c)`. -/
noncomputable def mlCrossingOps (ℏ G c R : ℝ) : ℝ :=
  mlMaxRate ℏ G c R * (R / c)

/-- Per-nat cosmic horizon mass `m_nat = ℏ H / (2π c²)` (`eq:per_nat_great_circle`). -/
noncomputable def perNatHorizonMass (ℏ c H : ℝ) : ℝ :=
  ℏ * H / (2 * Real.pi * c ^ 2)

/-- **Hubble-Sphere Dual Saturation & Minimal-Kugelblitz Landauer Bridge
(`thm:hubble_horizon_identities`(i)--(ii), `eq:hubble_dual_sat`, `eq:kugelblitz_hubble_bridge`)**:
`M_H = c³ / (2 G H)`, `R_s(M_H) = R_H`, `u(R_H) = 1`, `T_GH S_min = ℏ H`, and
`A(R_H) / A_min = S_BH(R_H) / S_min = M_H c² / (ℏ H) = (1/2) (R_H / ℓ_P)²`. -/
theorem hubble_dual_saturation_and_landauer_bridge {ℏ G c kB H : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hH : 0 < H) :
    hubbleMass G c H = c ^ 3 / (2 * G * H) ∧
      schwarzschildRadius G c (hubbleMass G c H) = hubbleRadius c H ∧
      SGM.Fields.bandwidthUtilization ℏ G c (hubbleMass G c H) (hubbleRadius c H) = 1 ∧
      gibbonsHawkingTemp ℏ kB H * kugelblitzMinEntropy kB = ℏ * H ∧
      sphereArea (hubbleRadius c H) / kugelblitzMinArea ℏ G c =
        (1 / 2) * (hubbleRadius c H / SGM.Fields.planckLength ℏ G c) ^ 2 ∧
      bhEntropy ℏ G c kB (hubbleRadius c H) / kugelblitzMinEntropy kB =
        (1 / 2) * (hubbleRadius c H / SGM.Fields.planckLength ℏ G c) ^ 2 ∧
      sphereArea (hubbleRadius c H) / kugelblitzMinArea ℏ G c =
        hubbleMass G c H * c ^ 2 / (ℏ * H) := by
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hH0 : H ≠ 0 := hH.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hMH : hubbleMass G c H = c ^ 3 / (2 * G * H) := by
    dsimp only [hubbleMass, criticalDensity, hubbleVolume, hubbleRadius]
    field_simp
    ring
  have hRs : schwarzschildRadius G c (hubbleMass G c H) = hubbleRadius c H := by
    rw [hMH]
    dsimp only [schwarzschildRadius, hubbleRadius]
    field_simp
  have hu : SGM.Fields.bandwidthUtilization ℏ G c (hubbleMass G c H) (hubbleRadius c H) = 1 := by
    rw [hMH]
    dsimp only [SGM.Fields.bandwidthUtilization, SGM.Fields.bekensteinDemand,
      SGM.Fields.holoScreenCapacity, SGM.Fields.holoCapacityDensity, SGM.Fields.vacThroughput,
      hubbleRadius]
    rw [hlP_sq]
    field_simp
  have hLand : gibbonsHawkingTemp ℏ kB H * kugelblitzMinEntropy kB = ℏ * H := by
    dsimp only [gibbonsHawkingTemp, kugelblitzMinEntropy]
    field_simp
  have hAmin := (kugelblitz_floor_identities kB hℏ hG hc).2.1
  have hCells1 : sphereArea (hubbleRadius c H) / kugelblitzMinArea ℏ G c =
      (1 / 2) * (hubbleRadius c H / SGM.Fields.planckLength ℏ G c) ^ 2 := by
    rw [hAmin]
    dsimp only [sphereArea]
    field_simp
    ring
  have hCells2 : bhEntropy ℏ G c kB (hubbleRadius c H) / kugelblitzMinEntropy kB =
      (1 / 2) * (hubbleRadius c H / SGM.Fields.planckLength ℏ G c) ^ 2 := by
    dsimp only [bhEntropy, kugelblitzMinEntropy]
    field_simp
  have hCells3 : sphereArea (hubbleRadius c H) / kugelblitzMinArea ℏ G c =
      hubbleMass G c H * c ^ 2 / (ℏ * H) := by
    rw [hCells1, hMH, div_pow, hlP_sq]
    dsimp only [hubbleRadius]
    field_simp
  exact ⟨hMH, hRs, hu, hLand, hCells1, hCells2, hCells3⟩

/-- **Planck-Luminosity Cosmic Power & Epoch-Independent Potential Census
(`thm:hubble_horizon_identities`(iii), (iv), (vii), `eq:hubble_planck_power`,
`eq:cosmic_potential_census`, `eq:uP_rho_c_cells`)**:
`M_H c² H = S_BH(R_H) T_GH H = c⁵ / (2 G) = L_P / 2`, interior potential census
`2π G ρ_c R_H² / c² = 3/4`, and `u_P / (ρ_c c²) = (8/3) (S_BH(R_H) / k_B)`. -/
theorem hubble_planck_power_and_potential_census {ℏ G c kB H : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hH : 0 < H) :
    hubbleMass G c H * c ^ 2 * H = c ^ 5 / (2 * G) ∧
      bhEntropy ℏ G c kB (hubbleRadius c H) * gibbonsHawkingTemp ℏ kB H * H =
        c ^ 5 / (2 * G) ∧
      c ^ 5 / (2 * G) = planckLuminosity G c / 2 ∧
      2 * Real.pi * G * criticalDensity G H * (hubbleRadius c H) ^ 2 / c ^ 2 = 3 / 4 ∧
      planckEnergyDensity ℏ G c / (criticalDensity G H * c ^ 2) =
        (8 / 3) * (bhEntropy ℏ G c kB (hubbleRadius c H) / kB) := by
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hMH := (hubble_dual_saturation_and_landauer_bridge hℏ hG hc hkB hH).1
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hH0 : H ≠ 0 := hH.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hMH]
    field_simp
  · dsimp only [bhEntropy, gibbonsHawkingTemp, hubbleRadius]
    rw [hlP_sq]
    field_simp
  · dsimp only [planckLuminosity]
    ring
  · dsimp only [criticalDensity, hubbleRadius]
    field_simp
    ring
  · dsimp only [planckEnergyDensity, criticalDensity, bhEntropy, hubbleRadius]
    rw [hlP_sq]
    field_simp

/-- **Scale-Invariant Ng--Margolus--Levitin Horizon Refresh & Per-Nat Horizon Great Circle
(`thm:hubble_horizon_identities`(v)--(vi), `eq:ng_ml_horizon_refresh`, `eq:per_nat_great_circle`)**:
`ν_max(R)² / N_BH(R) = ln 2 / (π³ t_P²)`, `(S_BH(R) / k_B) / N_ops(R, R/c) = π²`,
`m_nat = k_B T_GH / c²`, `ℏ / (m_nat c) = 2π R_H`, and `(S_BH(R_H) / k_B) m_nat = M_H`. -/
theorem ng_margolus_levitin_and_per_nat_identities {ℏ G c kB H R : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hH : 0 < H) (hR : 0 < R) :
    (mlMaxRate ℏ G c R) ^ 2 / bhBits ℏ G c R =
        Real.log 2 / (Real.pi ^ 3 * (planckTime ℏ G c) ^ 2) ∧
      (bhEntropy ℏ G c kB R / kB) / mlCrossingOps ℏ G c R = Real.pi ^ 2 ∧
      perNatHorizonMass ℏ c H = kB * gibbonsHawkingTemp ℏ kB H / c ^ 2 ∧
      ℏ / (perNatHorizonMass ℏ c H * c) = 2 * Real.pi * hubbleRadius c H ∧
      (bhEntropy ℏ G c kB (hubbleRadius c H) / kB) * perNatHorizonMass ℏ c H =
        hubbleMass G c H := by
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hMH := (hubble_dual_saturation_and_landauer_bridge hℏ hG hc hkB hH).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hH0 : H ≠ 0 := hH.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mlMaxRate, bhBits, planckTime]
    simp only [div_pow, hlP_sq]
    field_simp
  · dsimp only [bhEntropy, mlCrossingOps, mlMaxRate]
    rw [hlP_sq]
    field_simp
  · dsimp only [perNatHorizonMass, gibbonsHawkingTemp]
    field_simp
  · dsimp only [perNatHorizonMass, hubbleRadius]
    field_simp
  · rw [hMH]
    dsimp only [bhEntropy, perNatHorizonMass, hubbleRadius]
    rw [hlP_sq]
    field_simp

/-! ### Part 4: Dual UV--IR Laws, Wigner--Salecker Floor, Hölder Subadditivity & EM Bridge -/

/-- Bare holographic cube-root bridge scale `ℓ_br(R) = (ℓ_P² R)^{1/3}` (`eq:holo_bridge_cube_root`). -/
noncomputable def holoBridgeLength (ℏ G c R : ℝ) : ℝ :=
  ((SGM.Fields.planckLength ℏ G c) ^ 2 * R) ^ ((1 : ℝ) / 3)

/-- Non-collapsed CKN relativistic thermal entropy ceiling `S_rad^max(R; g_*) / k_B`
(`eq:ckn_pi_free_ceiling`). -/
noncomputable def cknEntropyCeilingOverKB (ℏ G c g_s R : ℝ) : ℝ :=
  (2 / 3) * (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) *
    (R / SGM.Fields.planckLength ℏ G c) ^ ((3 : ℝ) / 2)

/-- **Holographic Bridge Cubic Laws & Wigner--Salecker Operational Floor
(`thm:dual_uv_ir_holder`(i), `eq:holo_bridge_cube_root`, `eq:bridge_freq_mass_cubic`)**:
`ℓ_br(R)³ = ℓ_P² R`, `ω_S(R)³ = ω_P² (c / R)`, `m_S(R)³ = ℏ² (c / R) / (G c)`, and combining
Free-packet uncorrelated Salecker--Wigner spreading `dR_QM² ≥ 2 ℏ R / (m c)` (`dR_QM ≤ dR`) and a light-clock readout
whose areal radius satisfies `2 G m / c² ≤ dR_GR ≤ dR` eliminates `m` to enforce `4 ℓ_P² R ≤ dR_QM² dR_GR ≤ dR³`. -/
theorem holo_bridge_cubic_and_wigner_salecker_floor
    {ℏ G c m R dR_QM dR_GR dR : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) (hR : 0 < R)
    (hQM : 2 * ℏ * R / (m * c) ≤ dR_QM ^ 2)
    (hGR : 2 * G * m / c ^ 2 ≤ dR_GR)
    (hQM_nn : 0 ≤ dR_QM) (h_le1 : dR_QM ≤ dR) (h_le2 : dR_GR ≤ dR) :
    (holoBridgeLength ℏ G c R) ^ 3 = (SGM.Fields.planckLength ℏ G c) ^ 2 * R ∧
      (c / holoBridgeLength ℏ G c R) ^ 3 =
        (c / SGM.Fields.planckLength ℏ G c) ^ 2 * (c / R) ∧
      (ℏ / (c * holoBridgeLength ℏ G c R)) ^ 3 = ℏ ^ 2 * (c / R) / (G * c) ∧
      4 * (SGM.Fields.planckLength ℏ G c) ^ 2 * R ≤ dR_QM ^ 2 * dR_GR ∧
      4 * (SGM.Fields.planckLength ℏ G c) ^ 2 * R ≤ dR ^ 3 := by
  have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have h_base_pos : 0 < (SGM.Fields.planckLength ℏ G c) ^ 2 * R := by positivity
  have h_br_pos : 0 < holoBridgeLength ℏ G c R := by
    dsimp only [holoBridgeLength]
    exact Real.rpow_pos_of_pos h_base_pos _
  have h_cube : (holoBridgeLength ℏ G c R) ^ 3 = (SGM.Fields.planckLength ℏ G c) ^ 2 * R := by
    dsimp only [holoBridgeLength]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h_base_pos.le]
    norm_num
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
  have hbr0 : holoBridgeLength ℏ G c R ≠ 0 := h_br_pos.ne'
  have h_ws_prod : 4 * (SGM.Fields.planckLength ℏ G c) ^ 2 * R ≤ dR_QM ^ 2 * dR_GR := by
    have h1_pos : 0 ≤ 2 * ℏ * R / (m * c) := by positivity
    have h2_pos : 0 ≤ 2 * G * m / c ^ 2 := by positivity
    have h_mul := mul_le_mul hQM hGR h2_pos (le_trans h1_pos hQM)
    have h_id : (2 * ℏ * R / (m * c)) * (2 * G * m / c ^ 2) =
        4 * (SGM.Fields.planckLength ℏ G c) ^ 2 * R := by
      rw [hlP_sq]
      field_simp
      ring
    linarith
  have h_ws_cube : 4 * (SGM.Fields.planckLength ℏ G c) ^ 2 * R ≤ dR ^ 3 := by
    have hGR_nn : 0 ≤ dR_GR := le_trans (by positivity) hGR
    have h_sq_le : dR_QM ^ 2 ≤ dR ^ 2 := pow_le_pow_left₀ hQM_nn h_le1 2
    have h_dR_prod : dR_QM ^ 2 * dR_GR ≤ dR ^ 2 * dR :=
      mul_le_mul h_sq_le h_le2 hGR_nn (sq_nonneg dR)
    have h_cube_dR : dR ^ 2 * dR = dR ^ 3 := by ring
    linarith
  refine ⟨h_cube, ?_, ?_, h_ws_prod, h_ws_cube⟩
  · rw [div_pow, h_cube, div_pow]
    field_simp
  · rw [div_pow, mul_pow, h_cube, hlP_sq]
    field_simp

/-- **`π`-Free CKN Thermal Entropy Ceiling Identity (`thm:dual_uv_ir_holder`(ii),
`eq:ckn_pi_free_ceiling`)**:
`S_rad^max(R; g_*) / k_B = (2/3) (4 g_* / 45)^{1/4} (S_BH(R) / k_B)^{3/4}`. -/
theorem ckn_pi_free_bh_entropy_identity {ℏ G c kB g_s R : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB)
    (hgs : 0 ≤ g_s) (hR : 0 ≤ R) :
    cknEntropyCeilingOverKB ℏ G c g_s R =
      (2 / 3) * (4 * g_s / 45) ^ ((1 : ℝ) / 4) *
        (bhEntropy ℏ G c kB R / kB) ^ ((3 : ℝ) / 4) := by
  have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have h_ratio_nn : 0 ≤ R / SGM.Fields.planckLength ℏ G c := div_nonneg hR hlP_pos.le
  have h_bh_simp : bhEntropy ℏ G c kB R / kB =
      Real.pi * (R / SGM.Fields.planckLength ℏ G c) ^ 2 := by
    dsimp only [bhEntropy]
    field_simp
  rw [h_bh_simp]
  dsimp only [cknEntropyCeilingOverKB]
  have h_pi_split : (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) =
      (Real.pi ^ 3) ^ ((1 : ℝ) / 4) * (4 * g_s / 45) ^ ((1 : ℝ) / 4) := by
    have h_eq : 4 * Real.pi ^ 3 * g_s / 45 = Real.pi ^ 3 * (4 * g_s / 45) := by ring
    rw [h_eq, Real.mul_rpow (by positivity) (by positivity)]
  have h_pi34 : (Real.pi ^ 3) ^ ((1 : ℝ) / 4) = Real.pi ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul hpi_nn]
    norm_num
  have h_bh_split : (Real.pi * (R / SGM.Fields.planckLength ℏ G c) ^ 2) ^ ((3 : ℝ) / 4) =
      Real.pi ^ ((3 : ℝ) / 4) * ((R / SGM.Fields.planckLength ℏ G c) ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.mul_rpow hpi_nn (sq_nonneg _)
  have h_r_pow : ((R / SGM.Fields.planckLength ℏ G c) ^ 2) ^ ((3 : ℝ) / 4) =
      (R / SGM.Fields.planckLength ℏ G c) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h_ratio_nn]
    norm_num
  rw [h_pi_split, h_pi34, h_bh_split, h_r_pow]
  ring

/-- **Finite-Sum `(4, 4/3)` Hölder Inequality (`thm:dual_uv_ir_holder`(iii),
`eq:holder_subadditivity`)**:
For any `Finset` `s` and nonnegative sequences `V_j, E_j ≥ 0`,
`∑_{j ∈ s} V_j^{1/4} E_j^{3/4} ≤ (∑_{j ∈ s} V_j)^{1/4} (∑_{j ∈ s} E_j)^{3/4}`. -/
theorem finset_holder_quarter_three_quarters {ι : Type*} (s : Finset ι) (V E : ι → ℝ)
    (hV : ∀ j ∈ s, 0 ≤ V j) (hE : ∀ j ∈ s, 0 ≤ E j) :
    (∑ j ∈ s, (V j) ^ ((1 : ℝ) / 4) * (E j) ^ ((3 : ℝ) / 4)) ≤
      (∑ j ∈ s, V j) ^ ((1 : ℝ) / 4) * (∑ j ∈ s, E j) ^ ((3 : ℝ) / 4) := by
  let x : ι → ℝ := fun j => (V j) ^ ((1 : ℝ) / 4)
  let y : ι → ℝ := fun j => (E j) ^ ((1 : ℝ) / 4)
  have hx4 : ∀ j ∈ s, (x j) ^ 4 = V j := by
    intro j hj
    dsimp only [x]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (hV j hj)]
    norm_num
  have hy4 : ∀ j ∈ s, (y j) ^ 4 = E j := by
    intro j hj
    dsimp only [y]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (hE j hj)]
    norm_num
  have hy3 : ∀ j ∈ s, (y j) ^ 3 = (E j) ^ ((3 : ℝ) / 4) := by
    intro j hj
    dsimp only [y]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (hE j hj)]
    norm_num
  have hS_eq : (∑ j ∈ s, (V j) ^ ((1 : ℝ) / 4) * (E j) ^ ((3 : ℝ) / 4)) =
      ∑ j ∈ s, x j * (y j) ^ 3 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hy3 j hj]
  have hX_eq : (∑ j ∈ s, V j) = ∑ j ∈ s, (x j) ^ 4 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact (hx4 j hj).symm
  have hY_eq : (∑ j ∈ s, E j) = ∑ j ∈ s, (y j) ^ 4 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact (hy4 j hj).symm
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => x j * y j) (fun j => (y j) ^ 2)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => (x j) ^ 2) (fun j => (y j) ^ 2)
  have h_sum1 : (∑ j ∈ s, (x j * y j) * (y j) ^ 2) = ∑ j ∈ s, x j * (y j) ^ 3 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h_sum2 : (∑ j ∈ s, ((y j) ^ 2) ^ 2) = ∑ j ∈ s, (y j) ^ 4 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h_sum3 : (∑ j ∈ s, (x j) ^ 2 * (y j) ^ 2) = ∑ j ∈ s, (x j * y j) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h_sum4 : (∑ j ∈ s, ((x j) ^ 2) ^ 2) = ∑ j ∈ s, (x j) ^ 4 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_sum1, h_sum2] at hcs1
  rw [h_sum3, h_sum4, h_sum2] at hcs2
  set S := ∑ j ∈ s, x j * (y j) ^ 3
  set A := ∑ j ∈ s, (x j * y j) ^ 2
  set X := ∑ j ∈ s, (x j) ^ 4
  set Y := ∑ j ∈ s, (y j) ^ 4
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg ?_
    intro j hj
    have hxj : 0 ≤ x j := Real.rpow_nonneg (hV j hj) _
    have hyj : 0 ≤ y j := Real.rpow_nonneg (hE j hj) _
    positivity
  have hX_nn : 0 ≤ X := Finset.sum_nonneg (fun j _ => by positivity)
  have hY_nn : 0 ≤ Y := Finset.sum_nonneg (fun j _ => by positivity)
  have hS4_le : S ^ 4 ≤ X * Y ^ 3 := by
    have h_sq1 : (S ^ 2) ^ 2 ≤ (A * Y) ^ 2 := pow_le_pow_left₀ (sq_nonneg S) hcs1 2
    have h_sq2 : A ^ 2 * Y ^ 2 ≤ (X * Y) * Y ^ 2 :=
      mul_le_mul_of_nonneg_right hcs2 (sq_nonneg Y)
    calc
      S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ (A * Y) ^ 2 := h_sq1
      _ = A ^ 2 * Y ^ 2 := by ring
      _ ≤ (X * Y) * Y ^ 2 := h_sq2
      _ = X * Y ^ 3 := by ring
  have h_rpow := Real.rpow_le_rpow (by positivity : 0 ≤ S ^ 4) hS4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h_lhs : (S ^ 4) ^ ((1 : ℝ) / 4) = S := by
    rw [← Real.rpow_natCast S 4, ← Real.rpow_mul hS_nn]
    norm_num
  have h_rhs : (X * Y ^ 3) ^ ((1 : ℝ) / 4) = X ^ ((1 : ℝ) / 4) * Y ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow hX_nn (by positivity), ← Real.rpow_natCast Y 3, ← Real.rpow_mul hY_nn]
    norm_num
  rw [h_lhs, h_rhs] at h_rpow
  rw [hS_eq, hX_eq, hY_eq]
  exact h_rpow

/-- **Multi-Scale CKN Thermal Entropy Subadditivity (`thm:dual_uv_ir_holder`(iii),
`eq:holder_subadditivity`)**:
Any finite family of disjoint sub-regions (`∑ V_j ≤ V_tot`) satisfying global non-collapse
(`∑ E_j ≤ E_BH`) has total radiation entropy bounded by the global CKN ceiling
`C₀ V_tot^{1/4} E_BH^{3/4}`. -/
theorem ckn_multiscale_subadditivity {ι : Type*} (s : Finset ι) (V E : ι → ℝ)
    {C0 V_tot E_BH : ℝ}
    (hC0 : 0 ≤ C0) (hV : ∀ j ∈ s, 0 ≤ V j) (hE : ∀ j ∈ s, 0 ≤ E j)
    (hV_sum : (∑ j ∈ s, V j) ≤ V_tot) (hE_sum : (∑ j ∈ s, E j) ≤ E_BH) :
    (∑ j ∈ s, C0 * (V j) ^ ((1 : ℝ) / 4) * (E j) ^ ((3 : ℝ) / 4)) ≤
      C0 * V_tot ^ ((1 : ℝ) / 4) * E_BH ^ ((3 : ℝ) / 4) := by
  have h_hold := finset_holder_quarter_three_quarters s V E hV hE
  have hV_nn : 0 ≤ ∑ j ∈ s, V j := Finset.sum_nonneg hV
  have hE_nn : 0 ≤ ∑ j ∈ s, E j := Finset.sum_nonneg hE
  have hV_rpow : (∑ j ∈ s, V j) ^ ((1 : ℝ) / 4) ≤ V_tot ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hV_nn hV_sum (by norm_num)
  have hE_rpow : (∑ j ∈ s, E j) ^ ((3 : ℝ) / 4) ≤ E_BH ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hE_nn hE_sum (by norm_num)
  have h_prod : (∑ j ∈ s, V j) ^ ((1 : ℝ) / 4) * (∑ j ∈ s, E j) ^ ((3 : ℝ) / 4) ≤
      V_tot ^ ((1 : ℝ) / 4) * E_BH ^ ((3 : ℝ) / 4) :=
    mul_le_mul hV_rpow hE_rpow (Real.rpow_nonneg hE_nn _)
      (Real.rpow_nonneg (le_trans hV_nn hV_sum) _)
  have h_pull : (∑ j ∈ s, C0 * (V j) ^ ((1 : ℝ) / 4) * (E j) ^ ((3 : ℝ) / 4)) =
      C0 * ∑ j ∈ s, (V j) ^ ((1 : ℝ) / 4) * (E j) ^ ((3 : ℝ) / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_pull, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans h_hold h_prod) hC0

/-- **Sub-Black-Hole Area-Entropy Superadditivity (`∑ M_j² ≤ (∑ M_j)²`,
`eq:holder_subadditivity`)**:
For any `Finset` `s` and nonnegative masses `M_j ≥ 0`, `∑_{j ∈ s} M_j² ≤ (∑_{j ∈ s} M_j)²`. -/
theorem finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (M : ι → ℝ)
    (hM : ∀ j ∈ s, 0 ≤ M j) :
    (∑ j ∈ s, (M j) ^ 2) ≤ (∑ j ∈ s, M j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_nn : 0 ≤ M a := hM a (Finset.mem_insert_self a t)
    have ht_nn : ∀ j ∈ t, 0 ≤ M j := fun j hj => hM j (Finset.mem_insert_of_mem hj)
    have ht_sum_nn : 0 ≤ ∑ j ∈ t, M j := Finset.sum_nonneg ht_nn
    have h_ih := ih ht_nn
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h_cross : 0 ≤ 2 * M a * (∑ j ∈ t, M j) := by positivity
    have h_exp : (M a + ∑ j ∈ t, M j) ^ 2 =
        (M a) ^ 2 + (∑ j ∈ t, M j) ^ 2 + 2 * M a * (∑ j ∈ t, M j) := by ring
    linarith

/-- **Conditional Electromagnetic Holographic-Bridge Algebraic Closure
(`prop:conditional_em_bridge`, `eq:conditional_H0_Lambda`, `eq:N_hierarchy`)**:
Under Hypothesis H1 (`r_e = α_fs ℏ / (m_e c)`, `re_holo = k_holo r_e`, `R_H = c / H₀`,
`Λ_dS = 3 H₀² / c²`, `N_holo = re_holo² / ℓ_P²`):
1. `re_holo³ = ℓ_P² R_H ↔ ℏ G = H₀ c² re_holo³`.
2. When `re_holo³ = ℓ_P² R_H` and `k_holo³ = π / 2`, we have
   `Λ_dS = (12 / π²) ℓ_P⁴ / r_e⁶ = (12 / π²) G² m_e⁶ / (α_fs⁶ ℏ⁴)`, `R_H / re_holo = N_holo`,
   and `α_G(m_e) = (k_holo α_fs)² / N_holo`. -/
theorem conditional_em_bridge_closure {ℏ G c H0 m_e alpha_fs k_holo : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hH0 : 0 < H0)
    (hme : 0 < m_e) (hafs : 0 < alpha_fs) (hk : 0 < k_holo) :
    let r_e := alpha_fs * ℏ / (m_e * c)
    let re_holo := k_holo * r_e
    let RH := c / H0
    let Lam_dS := 3 * H0 ^ 2 / c ^ 2
    let N_holo := re_holo ^ 2 / (SGM.Fields.planckLength ℏ G c) ^ 2
    (re_holo ^ 3 = (SGM.Fields.planckLength ℏ G c) ^ 2 * RH ↔
        ℏ * G = H0 * c ^ 2 * re_holo ^ 3) ∧
      (re_holo ^ 3 = (SGM.Fields.planckLength ℏ G c) ^ 2 * RH →
        k_holo ^ 3 = Real.pi / 2 →
        Lam_dS = (12 / Real.pi ^ 2) * (SGM.Fields.planckLength ℏ G c) ^ 4 / r_e ^ 6 ∧
          Lam_dS = (12 / Real.pi ^ 2) * G ^ 2 * m_e ^ 6 / (alpha_fs ^ 6 * ℏ ^ 4) ∧
          RH / re_holo = N_holo ∧
          gravCoupling ℏ G c m_e = (k_holo * alpha_fs) ^ 2 / N_holo) := by
  intro r_e re_holo RH Lam_dS N_holo
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hlP4 : (SGM.Fields.planckLength ℏ G c) ^ 4 = (ℏ * G / c ^ 3) ^ 2 := by
    calc
      (SGM.Fields.planckLength ℏ G c) ^ 4 = ((SGM.Fields.planckLength ℏ G c) ^ 2) ^ 2 := by ring
      _ = (ℏ * G / c ^ 3) ^ 2 := by rw [hlP_sq]
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hH0_ne : H0 ≠ 0 := hH0.ne'
  have hme0 : m_e ≠ 0 := hme.ne'
  have hafs0 : alpha_fs ≠ 0 := hafs.ne'
  have hk0 : k_holo ≠ 0 := hk.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hre_pos : 0 < r_e := by dsimp only [r_e]; positivity
  have hre0 : r_e ≠ 0 := hre_pos.ne'
  have hreh_pos : 0 < re_holo := by dsimp only [re_holo]; positivity
  have hreh0 : re_holo ≠ 0 := hreh_pos.ne'
  have h_iff : re_holo ^ 3 = (SGM.Fields.planckLength ℏ G c) ^ 2 * RH ↔
      ℏ * G = H0 * c ^ 2 * re_holo ^ 3 := by
    dsimp only [RH]
    rw [hlP_sq]
    constructor <;> intro h
    · field_simp at h
      rw [← h]
      ring
    · field_simp
      rw [h]
      ring
  refine ⟨h_iff, ?_⟩
  intro h_br hk3
  have h_hg : ℏ * G = H0 * c ^ 2 * re_holo ^ 3 := h_iff.mp h_br
  have h_H0 : H0 = ℏ * G / (c ^ 2 * re_holo ^ 3) := by
    rw [h_hg]
    field_simp
  have hk6 : k_holo ^ 6 = Real.pi ^ 2 / 4 := by
    calc
      k_holo ^ 6 = (k_holo ^ 3) ^ 2 := by ring
      _ = (Real.pi / 2) ^ 2 := by rw [hk3]
      _ = Real.pi ^ 2 / 4 := by ring
  have hreh6 : re_holo ^ 6 = (Real.pi ^ 2 / 4) * r_e ^ 6 := by
    dsimp only [re_holo]
    rw [mul_pow, hk6]
  have hLam1 : Lam_dS = (12 / Real.pi ^ 2) * (SGM.Fields.planckLength ℏ G c) ^ 4 / r_e ^ 6 := by
    dsimp only [Lam_dS]
    rw [h_H0, hlP4]
    field_simp
    rw [hreh6]
    ring
  have hLam2 : Lam_dS = (12 / Real.pi ^ 2) * G ^ 2 * m_e ^ 6 / (alpha_fs ^ 6 * ℏ ^ 4) := by
    rw [hLam1, hlP4]
    dsimp only [r_e]
    field_simp
  have hN : RH / re_holo = N_holo := by
    dsimp only [N_holo]
    have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
      dsimp only [SGM.Fields.planckLength]
      exact Real.sqrt_pos.mpr (by positivity)
    have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
    have hRH_eq : RH = re_holo ^ 3 / (SGM.Fields.planckLength ℏ G c) ^ 2 := by
      rw [h_br]
      field_simp
    rw [hRH_eq]
    field_simp
  have haG : gravCoupling ℏ G c m_e = (k_holo * alpha_fs) ^ 2 / N_holo := by
    dsimp only [gravCoupling, N_holo, re_holo, r_e]
    rw [hlP_sq]
    field_simp
  exact ⟨hLam1, hLam2, hN, haG⟩

/-- **Shifted Sachs--Riccati Gr\"onwall Barrier ODE (`app:raychaudhuri_gronwall`, `eq:sachs_system`)**:
For any uniform curvature bound `K > 0`, initial shear shift `y0 : ℝ`, and affine displacement `s`
with `cos(√(3 K) s + arctan(√(3 / (4 K)) y0)) ≠ 0`, the shifted closed-form tangent barrier
`Y(s) = √(4 K / 3) tan(√(3 K) s + arctan(√(3 / (4 K)) y0))` satisfies `Y(0) = y0` and
solves the exact nonlinear Riccati ODE `Y'(s) = (3/2) Y(s)² + 2 K`. -/
theorem hasDerivAt_sachs_riccati_barrier {K y0 s : ℝ} (hK : 0 < K)
    (hcos : Real.cos (Real.sqrt (3 * K) * s + Real.arctan (Real.sqrt (3 / (4 * K)) * y0)) ≠ 0) :
    let Y : ℝ → ℝ := fun u =>
      Real.sqrt (4 * K / 3) *
        Real.tan (Real.sqrt (3 * K) * u + Real.arctan (Real.sqrt (3 / (4 * K)) * y0))
    Y 0 = y0 ∧ HasDerivAt Y ((3 / 2) * (Y s) ^ 2 + 2 * K) s := by
  intro Y
  have hprod_inv : Real.sqrt (4 * K / 3) * Real.sqrt (3 / (4 * K)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (4 * K / 3) * (3 / (4 * K)) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  refine ⟨?_, ?_⟩
  · dsimp only [Y]
    rw [mul_zero, zero_add, Real.tan_arctan, ← mul_assoc, hprod_inv, one_mul]
  · have hd_arg :
        HasDerivAt (fun u => Real.sqrt (3 * K) * u + Real.arctan (Real.sqrt (3 / (4 * K)) * y0))
          (Real.sqrt (3 * K)) s := by
      simpa using ((hasDerivAt_id s).const_mul (Real.sqrt (3 * K))).add_const
        (Real.arctan (Real.sqrt (3 / (4 * K)) * y0))
    have hd_tan := (hasDerivAt_tan_of_cos_ne_zero hcos).comp s hd_arg
    have hd_Y := hd_tan.const_mul (Real.sqrt (4 * K / 3))
    refine hd_Y.congr_deriv ?_
    set θ := Real.sqrt (3 * K) * s + Real.arctan (Real.sqrt (3 / (4 * K)) * y0)
    have hsq_4k3 : (Real.sqrt (4 * K / 3)) ^ 2 = 4 * K / 3 := Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt (4 * K / 3) * Real.sqrt (3 * K) = 2 * K := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : (4 * K / 3) * (3 * K) = (2 * K) ^ 2 := by ring
      rw [hmul, Real.sqrt_sq (by positivity)]
    have hsec : 1 / (Real.cos θ) ^ 2 = 1 + (Real.tan θ) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hcos' : Real.cos θ ≠ 0 := hcos
      field_simp [hcos']
      linarith
    dsimp only [Y]
    change Real.sqrt (4 * K / 3) * (1 / (Real.cos θ) ^ 2 * Real.sqrt (3 * K)) =
      3 / 2 * (Real.sqrt (4 * K / 3) * Real.tan θ) ^ 2 + 2 * K
    rw [hsec, mul_pow, hsq_4k3]
    have h_rhs : Real.sqrt (4 * K / 3) * ((1 + (Real.tan θ) ^ 2) * Real.sqrt (3 * K)) =
        (Real.sqrt (4 * K / 3) * Real.sqrt (3 * K)) * (1 + (Real.tan θ) ^ 2) := by
      ring
    rw [h_rhs, hprod]
    ring

/-- **Quantum-Cosmological Identity and Closed-Form Geometric Fine-Structure Relation
(`prop:qci_alpha_bridge`, `eq:holographic_bridge_extracted`, `eq:qci_fundamental`,
`eq:alpha_from_bridge`)**:
Under Hypothesis H1 (`k_holo³ = π / 2`, `r_e = α_fs ƛ_{C,e}`, `r_e_holo = k_holo r_e`,
`ƛ_{C,holo} = k_holo ƛ_{C,e}`, `R_H = c / H_0`):
1. The 3D/2D/1D holographic bridge `r_e_holo³ = ℓ_P² R_H`, the fundamental-constant QCI
   `ℏ G = H_0 c² r_e_holo³`, and the closed-form geometric fine-structure relation
   `α_fs = (1/k_holo) (ℓ_P / ƛ_{C,e})^{2/3} (R_H / ƛ_{C,e})^{1/3}` are pairwise logically
   equivalent (formalizing strict non-circularity).
2. Whenever the bridge holds, cosmological specific power equals `c² H_0 = L_P / (2 M_H)`,
   and all three closed forms of `α_fs` coincide identically:
   `(ℓ_P / ƛ_{C,holo})^{2/3} (R_H / ƛ_{C,holo})^{1/3} = (1/k_holo) (ℓ_P / ƛ_{C,e})^{2/3} (R_H / ƛ_{C,e})^{1/3} = (2 G m_e³ c / (π ℏ² H_0))^{1/3}`. -/
theorem qci_and_fine_structure_geometric_bridge
    {ℏ G c H0 m_e alpha_fs k_holo : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hH0 : 0 < H0)
    (hme : 0 < m_e) (hafs : 0 < alpha_fs) (hk : 0 < k_holo)
    (hk3 : k_holo ^ 3 = Real.pi / 2) :
    let lP := SGM.Fields.planckLength ℏ G c
    let lC := ℏ / (m_e * c)
    let lC_holo := k_holo * lC
    let re_holo := k_holo * (alpha_fs * lC)
    let RH := c / H0
    (re_holo ^ 3 = lP ^ 2 * RH ↔ ℏ * G = H0 * c ^ 2 * re_holo ^ 3) ∧
    (re_holo ^ 3 = lP ^ 2 * RH ↔
      alpha_fs = (1 / k_holo) * (lP / lC) ^ ((2 : ℝ) / 3) * (RH / lC) ^ ((1 : ℝ) / 3)) ∧
    (re_holo ^ 3 = lP ^ 2 * RH →
      c ^ 2 * H0 = planckLuminosity G c / (2 * hubbleMass G c H0) ∧
      alpha_fs = (lP / lC_holo) ^ ((2 : ℝ) / 3) * (RH / lC_holo) ^ ((1 : ℝ) / 3) ∧
      alpha_fs = (2 * G * m_e ^ 3 * c / (Real.pi * ℏ ^ 2 * H0)) ^ ((1 : ℝ) / 3)) := by
  intro lP lC lC_holo re_holo RH
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (by positivity)
  have hlP_sq : lP ^ 2 = ℏ * G / c ^ 3 := Real.sq_sqrt (by positivity)
  have hlC_pos : 0 < lC := by dsimp only [lC]; positivity
  have hlCh_pos : 0 < lC_holo := by dsimp only [lC_holo]; positivity
  have hRH_pos : 0 < RH := by dsimp only [RH]; positivity
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hH0_0 : H0 ≠ 0 := hH0.ne'
  have hme0 : m_e ≠ 0 := hme.ne'
  have hk0 : k_holo ≠ 0 := hk.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_qci_iff : re_holo ^ 3 = lP ^ 2 * RH ↔ ℏ * G = H0 * c ^ 2 * re_holo ^ 3 := by
    dsimp only [RH]
    rw [hlP_sq]
    constructor <;> intro h
    · field_simp at h; rw [← h]; ring
    · field_simp; rw [h]; ring
  have h_rhs_cube : ((1 / k_holo) * (lP / lC) ^ ((2 : ℝ) / 3) * (RH / lC) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
      (lP ^ 2 * RH) / (k_holo ^ 3 * lC ^ 3) := by
    have h1 : ((lP / lC) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (lP / lC) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2 : ((RH / lC) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = RH / lC := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, mul_pow, h1, h2]
    field_simp
  have h_rhs_pos : 0 < (1 / k_holo) * (lP / lC) ^ ((2 : ℝ) / 3) * (RH / lC) ^ ((1 : ℝ) / 3) := by
    have hp1 : 0 < (lP / lC) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    have hp2 : 0 < (RH / lC) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have cube_inj : ∀ {x y : ℝ}, 0 < x → 0 < y → x ^ (3 : ℕ) = y ^ (3 : ℕ) → x = y := by
    intro x y hx hy hxy
    have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linarith
    have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by positivity
    nlinarith
  have h_alpha_iff : re_holo ^ 3 = lP ^ 2 * RH ↔
      alpha_fs = (1 / k_holo) * (lP / lC) ^ ((2 : ℝ) / 3) * (RH / lC) ^ ((1 : ℝ) / 3) := by
    constructor
    · intro hbr
      have hcub : alpha_fs ^ (3 : ℕ) =
          ((1 / k_holo) * (lP / lC) ^ ((2 : ℝ) / 3) * (RH / lC) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [h_rhs_cube]
        have hre3 : re_holo ^ 3 = k_holo ^ 3 * alpha_fs ^ 3 * lC ^ 3 := by
          dsimp only [re_holo]; ring
        rw [← hbr, hre3]
        have hlC0 : lC ≠ 0 := hlC_pos.ne'
        field_simp
      exact cube_inj hafs h_rhs_pos hcub
    · intro ha
      have hcub := congrArg (fun x => x ^ (3 : ℕ)) ha
      rw [h_rhs_cube] at hcub
      have hlC0 : lC ≠ 0 := hlC_pos.ne'
      have hre3 : re_holo ^ 3 = k_holo ^ 3 * alpha_fs ^ 3 * lC ^ 3 := by
        dsimp only [re_holo]; ring
      rw [hre3, hcub]
      field_simp
  refine ⟨h_qci_iff, h_alpha_iff, ?_⟩
  intro hbr
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [planckLuminosity, hubbleMass, criticalDensity, hubbleVolume, hubbleRadius]
    field_simp
    ring
  · have h_holo_cube : ((lP / lC_holo) ^ ((2 : ℝ) / 3) * (RH / lC_holo) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        alpha_fs ^ (3 : ℕ) := by
      have h1 : ((lP / lC_holo) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (lP / lC_holo) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
      have h2 : ((RH / lC_holo) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = RH / lC_holo := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
      rw [mul_pow, h1, h2]
      have hre3 : re_holo ^ 3 = alpha_fs ^ 3 * lC_holo ^ 3 := by
        dsimp only [re_holo, lC_holo]; ring
      have hlCh0 : lC_holo ≠ 0 := hlCh_pos.ne'
      have hnum : lP ^ 2 * RH = alpha_fs ^ 3 * lC_holo ^ 3 := hbr.symm.trans hre3
      field_simp
      linarith
    have hpos : 0 < (lP / lC_holo) ^ ((2 : ℝ) / 3) * (RH / lC_holo) ^ ((1 : ℝ) / 3) := by
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    exact (cube_inj hpos hafs h_holo_cube).symm
  · have h_elem_cube : ((2 * G * m_e ^ 3 * c / (Real.pi * ℏ ^ 2 * H0)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        alpha_fs ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
      have hqci : ℏ * G = H0 * c ^ 2 * re_holo ^ 3 := h_qci_iff.mp hbr
      have hre3 : re_holo ^ 3 = (Real.pi / 2) * alpha_fs ^ 3 * (ℏ / (m_e * c)) ^ 3 := by
        dsimp only [re_holo, lC]
        calc
          (k_holo * (alpha_fs * (ℏ / (m_e * c)))) ^ 3
              = k_holo ^ 3 * alpha_fs ^ 3 * (ℏ / (m_e * c)) ^ 3 := by ring
          _ = (Real.pi / 2) * alpha_fs ^ 3 * (ℏ / (m_e * c)) ^ 3 := by rw [hk3]
      rw [hre3] at hqci
      field_simp at hqci ⊢
      linarith
    have hpos : 0 < (2 * G * m_e ^ 3 * c / (Real.pi * ℏ ^ 2 * H0)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact (cube_inj hpos hafs h_elem_cube).symm

/-- **Weyl--Eddington--Dirac `10^40` Power Ladder and `N_holo^3` Vacuum-Catastrophe Identities
(`prop:large_numbers_vacuum_catastrophe`, `eq:N_power_ladder_identities`,
`eq:vacuum_catastrophe_N3`)**:
Under Hypothesis H1 (`re_holo³ = ℓ_P² R_H`, `N_holo = re_holo² / ℓ_P²`, `m_S = ℏ / (c re_holo)`):
1. Scale ladder: `(re_holo / ℓ_P)² = N_holo`, `R_H / re_holo = N_holo`,
   `(R_H / ℓ_P)² = N_holo³`, and `2 M_H / m_P = R_H / ℓ_P`.
2. Cosmic force & mass census: `α_fs / α_G(m_e) = N_holo / (k_holo² α_fs)`,
   `α_G(m_e) = (m_e / M_H) (R_H / (2 ƛ_{C,e}))`,
   `(R_H / re_holo)² = N_holo²`, and `2 M_H / m_S = N_holo²`.
3. Vacuum catastrophe as `N_holo³` horizon state count:
   `S_BH / k_B = π N_holo³`, `N_ops^ML = N_holo³ / π`,
   `Λ_dS ℓ_P² = 3 / N_holo³`,
   `u_P / (ρ_c c²) = (8 / 3) (S_BH / k_B) = (8 π / 3) N_holo³ = (8 π / 3) (R_H / ℓ_P) (re_holo / ℓ_P)³`,
   and CKN 3D loop-cutoff suppression `(ℓ_P / re_holo)⁴ = 1 / N_holo²` vs.
   `(ℓ_P / √(ℓ_P R_H))⁴ = 1 / N_holo³`. -/
theorem large_numbers_and_vacuum_catastrophe_bridge
    {ℏ G c H0 m_e alpha_fs k_holo : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hH0 : 0 < H0)
    (hme : 0 < m_e) (hafs : 0 < alpha_fs) (hk : 0 < k_holo)
    (hbr : (k_holo * (alpha_fs * (ℏ / (m_e * c)))) ^ 3 =
      (SGM.Fields.planckLength ℏ G c) ^ 2 * (c / H0)) :
    let lP := SGM.Fields.planckLength ℏ G c
    let mP := Real.sqrt (ℏ * c / G)
    let EP := Real.sqrt (ℏ * c ^ 5 / G)
    let lC := ℏ / (m_e * c)
    let re_holo := k_holo * (alpha_fs * lC)
    let RH := c / H0
    let VH := hubbleVolume c H0
    let N_cells := (1 / 2 : ℝ) * (RH / lP) ^ 2
    let MH := hubbleMass G c H0
    let mS := ℏ / (c * re_holo)
    let N_holo := re_holo ^ 2 / lP ^ 2
    let RK := Real.sqrt (re_holo * RH)
    let SBH := Real.pi * (RH / lP) ^ 2
    let Nops := (RH / lP) ^ 2 / Real.pi
    let Lam_dS := 3 * H0 ^ 2 / c ^ 2
    let uP := c ^ 7 / (ℏ * G ^ 2)
    let rhoc_c2 := criticalDensity G H0 * c ^ 2
    (re_holo / lP) ^ 2 = N_holo ∧
    RH / re_holo = N_holo ∧
    RK = lP * N_holo ∧
    alpha_fs / gravCoupling ℏ G c m_e = N_holo / (k_holo ^ 2 * alpha_fs) ∧
    gravCoupling ℏ G c m_e = (m_e / MH) * (RH / (2 * lC)) ∧
    2 * MH / mP = RH / lP ∧
    (RH / re_holo) ^ 2 = N_holo ^ 2 ∧
    2 * MH / mS = N_holo ^ 2 ∧
    SBH = Real.pi * N_holo ^ 3 ∧
    Nops = N_holo ^ 3 / Real.pi ∧
    Lam_dS * lP ^ 2 = 3 / N_holo ^ 3 ∧
    (VH / lP ^ 3) / N_cells = (8 * Real.pi / 3) * (RH / lP) ∧
    EP / (ℏ * H0) = RH / lP ∧
    uP / rhoc_c2 = ((VH / lP ^ 3) / N_cells) * (EP / (ℏ * H0)) ∧
    uP / rhoc_c2 = (8 / 3) * SBH ∧
    uP / rhoc_c2 = (8 * Real.pi / 3) * N_holo ^ 3 ∧
    uP / rhoc_c2 = (8 * Real.pi / 3) * (RH / lP) * (re_holo / lP) ^ 3 ∧
    (lP / re_holo) ^ 4 = 1 / N_holo ^ 2 ∧
    (lP / Real.sqrt (lP * RH)) ^ 4 = 1 / N_holo ^ 3 := by
  intro lP mP EP lC re_holo RH VH N_cells MH mS N_holo RK SBH Nops Lam_dS uP rhoc_c2
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (by positivity)
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (by positivity)
  have hEP_pos : 0 < EP := Real.sqrt_pos.mpr (by positivity)
  have hlP_sq : lP ^ 2 = ℏ * G / c ^ 3 := Real.sq_sqrt (by positivity)
  have hmP_sq : mP ^ 2 = ℏ * c / G := Real.sq_sqrt (by positivity)
  have hEP_sq : EP ^ 2 = ℏ * c ^ 5 / G := Real.sq_sqrt (by positivity)
  have hlC_pos : 0 < lC := by dsimp only [lC]; positivity
  have hre_pos : 0 < re_holo := by dsimp only [re_holo]; positivity
  have hRH_pos : 0 < RH := by dsimp only [RH]; positivity
  have hN_pos : 0 < N_holo := by dsimp only [N_holo]; positivity
  have hMH_eq : MH = c ^ 2 * RH / (2 * G) := by
    dsimp only [MH, hubbleMass, criticalDensity, hubbleVolume, hubbleRadius, RH]
    field_simp
    ring
  have hbr' : re_holo ^ 3 = lP ^ 2 * RH := hbr
  have hRH_eq : RH = re_holo ^ 3 / lP ^ 2 := by
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    rw [hbr']
    field_simp
  have hRH_re : RH / re_holo = N_holo := by
    have hre0 : re_holo ≠ 0 := hre_pos.ne'
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    dsimp only [N_holo]
    rw [hRH_eq]
    field_simp
  have hRK_eq : RK = lP * N_holo := by
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hsq : RK ^ 2 = (lP * N_holo) ^ 2 := by
      dsimp only [RK, N_holo]
      rw [Real.sq_sqrt (by positivity), hRH_eq]
      field_simp
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
  have hRH_lP_sq : (RH / lP) ^ 2 = N_holo ^ 3 := by
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    dsimp only [N_holo]
    rw [hRH_eq]
    field_simp
  have hMH_mP : 2 * MH / mP = RH / lP := by
    have hmP0 : mP ≠ 0 := hmP_pos.ne'
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hG0 : G ≠ 0 := hG.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hc2lP_eq : c ^ 2 * lP = G * mP := by
      have hsq : (c ^ 2 * lP) ^ 2 = (G * mP) ^ 2 := by
        rw [mul_pow, mul_pow, hlP_sq, hmP_sq]
        field_simp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [hMH_eq]
    field_simp
    nlinarith [hc2lP_eq]
  have hV_over_Ncells : (VH / lP ^ 3) / N_cells = (8 * Real.pi / 3) * (RH / lP) := by
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hRH0 : RH ≠ 0 := hRH_pos.ne'
    have hVH_eq : VH = (4 / 3 : ℝ) * Real.pi * RH ^ 3 := by
      dsimp only [VH, hubbleVolume, hubbleRadius, RH]
    rw [hVH_eq]
    dsimp only [N_cells]
    field_simp
    ring
  have hEP_over_hH : EP / (ℏ * H0) = RH / lP := by
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hEP_lP : EP * lP = ℏ * c := by
      have hsq : (EP * lP) ^ 2 = (ℏ * c) ^ 2 := by
        rw [mul_pow, hEP_sq, hlP_sq]
        field_simp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [div_eq_div_iff (by positivity) hlP0, hEP_lP]
    dsimp only [RH]
    field_simp
  have h_uP_ratio : uP / rhoc_c2 = (8 * Real.pi / 3) * (RH / lP) ^ 2 := by
    dsimp only [uP, rhoc_c2, criticalDensity, RH]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [div_pow, hlP_sq]
    field_simp
  refine ⟨?_, hRH_re, hRK_eq, ?_, ?_, hMH_mP, ?_, ?_, ?_, ?_, ?_, hV_over_Ncells, hEP_over_hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [N_holo]; rw [div_pow]
  · dsimp only [gravCoupling, N_holo, re_holo, lC]
    rw [hlP_sq]
    field_simp
  · dsimp only [gravCoupling, lC]
    rw [hMH_eq]
    field_simp
  · rw [hRH_re]
  · have hre0 : re_holo ≠ 0 := hre_pos.ne'
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hG0 : G ≠ 0 := hG.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hℏ0 : ℏ ≠ 0 := hℏ.ne'
    dsimp only [mS, N_holo]
    rw [hMH_eq, hRH_eq]
    field_simp
    rw [hlP_sq]
    field_simp
  · dsimp only [SBH]; rw [hRH_lP_sq]
  · dsimp only [Nops]; rw [hRH_lP_sq]
  · dsimp only [Lam_dS]
    have hN0 : N_holo ≠ 0 := hN_pos.ne'
    have hRH0 : RH ≠ 0 := hRH_pos.ne'
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hLam_RH : Lam_dS * lP ^ 2 = 3 / (RH / lP) ^ 2 := by
      dsimp only [Lam_dS, RH]
      field_simp
    rw [hLam_RH, hRH_lP_sq]
  · rw [h_uP_ratio, hV_over_Ncells, hEP_over_hH]; ring
  · rw [h_uP_ratio]; dsimp only [SBH]; ring
  · rw [h_uP_ratio, hRH_lP_sq]
  · rw [h_uP_ratio]
    have hprod : (RH / lP) ^ 2 = (RH / lP) * (re_holo / lP) ^ 3 := by
      have hlP0 : lP ≠ 0 := hlP_pos.ne'
      rw [hRH_eq]
      field_simp
    rw [hprod]
    ring
  · dsimp only [N_holo]
    have hre0 : re_holo ≠ 0 := hre_pos.ne'
    have hlP0 : lP ≠ 0 := hlP_pos.ne'
    field_simp
  · have hlP0 : lP ≠ 0 := hlP_pos.ne'
    have hRH0 : RH ≠ 0 := hRH_pos.ne'
    have hsq : (Real.sqrt (lP * RH)) ^ 4 = (lP * RH) ^ 2 := by
      calc
        (Real.sqrt (lP * RH)) ^ 4 = ((Real.sqrt (lP * RH)) ^ 2) ^ 2 := by ring
        _ = (lP * RH) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [div_pow, hsq, ← hRH_lP_sq]
    field_simp

/-- **Average vs.\ Marginal Horizon Energy per Bit, Equipartition Factor of Two, and 1-Bit
Margolus--Levitin Bound** (`rem:horizon_average_marginal_equipartition`,
Eq.~\eqref{eq:horizon_avg_marginal_tperp}):
From `E_H(H) = c⁵/(2 G H)` and `N_BH(H) = π c⁵/(G ℏ H² ln 2)`:
1. Average energy per horizon bit equals `k_B T_GH ln 2`.
2. Along varying `H`, `dE_H/dH` and `dN_BH/dH` yield the exact marginal ratio
   `(dE_H/dH) / (dN_BH/dH) = (1/2) k_B T_GH ln 2`, half the fixed-epoch average.
3. Padmanabhan--Verlinde equipartition energy `(1/2)(A_H/ℓ_P²) k_B T_GH = 2 S_BH T_GH = 2 E_H`.
4. Single-bit Margolus--Levitin orthogonalization bound for a time-independent Hamiltonian `t_ML = πℏ/(2 k_B T_GH ln 2) = (π²/ln 2) H⁻¹`. -/
theorem horizon_average_marginal_equipartition_and_tperp
    {ℏ c G kB H : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) (hkB : 0 < kB) (hH : 0 < H) :
    let lP := Real.sqrt (ℏ * G / c ^ 3)
    let RH := c / H
    let AH := 4 * Real.pi * RH ^ 2
    let EH := fun h : ℝ => c ^ 5 / (2 * G * h)
    let SBH := fun h : ℝ => Real.pi * kB * c ^ 5 / (G * ℏ * h ^ 2)
    let NBH := fun h : ℝ => SBH h / (kB * Real.log 2)
    let TGH := ℏ * H / (2 * Real.pi * kB)
    let Eeq := (1 / 2 : ℝ) * (AH / lP ^ 2) * kB * TGH
    let t_perp := Real.pi * ℏ / (2 * (kB * TGH * Real.log 2))
    EH H / NBH H = kB * TGH * Real.log 2 ∧
      HasDerivAt EH (-(c ^ 5 / (2 * G * H ^ 2))) H ∧
      HasDerivAt NBH (-(2 * Real.pi * c ^ 5 / (G * ℏ * Real.log 2 * H ^ 3))) H ∧
      (-(c ^ 5 / (2 * G * H ^ 2))) /
          (-(2 * Real.pi * c ^ 5 / (G * ℏ * Real.log 2 * H ^ 3))) =
        (1 / 2 : ℝ) * kB * TGH * Real.log 2 ∧
      Eeq = 2 * SBH H * TGH ∧
      Eeq = 2 * EH H ∧
      t_perp = Real.pi ^ 2 / (Real.log 2 * H) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlP_sq : (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (by positivity)
  have hd_EH : HasDerivAt (fun h : ℝ => c ^ 5 / (2 * G * h)) (-(c ^ 5 / (2 * G * H ^ 2))) H := by
    have hden : HasDerivAt (fun h : ℝ => 2 * G * h) (2 * G) H := by
      simpa using (hasDerivAt_id H).const_mul (2 * G)
    refine ((hasDerivAt_const H (c ^ 5)).div hden (by positivity)).congr_deriv ?_
    field_simp
    ring
  have hd_NBH : HasDerivAt (fun h : ℝ => Real.pi * kB * c ^ 5 / (G * ℏ * h ^ 2) / (kB * Real.log 2))
      (-(2 * Real.pi * c ^ 5 / (G * ℏ * Real.log 2 * H ^ 3))) H := by
    have hpow : HasDerivAt (fun h : ℝ => h ^ 2) (2 * H) H := by
      simpa using hasDerivAt_pow 2 H
    have hden : HasDerivAt (fun h : ℝ => G * ℏ * h ^ 2) (G * ℏ * (2 * H)) H :=
      hpow.const_mul (G * ℏ)
    have hSBH : HasDerivAt (fun h : ℝ => Real.pi * kB * c ^ 5 / (G * ℏ * h ^ 2))
        ((0 * (G * ℏ * H ^ 2) - Real.pi * kB * c ^ 5 * (G * ℏ * (2 * H))) /
          (G * ℏ * H ^ 2) ^ 2) H :=
      (hasDerivAt_const H (Real.pi * kB * c ^ 5)).div hden (by positivity)
    refine (hSBH.div_const (kB * Real.log 2)).congr_deriv ?_
    field_simp
    ring
  refine ⟨?_, hd_EH, hd_NBH, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [hlP_sq]; field_simp; norm_num
  · rw [hlP_sq]; field_simp; norm_num
  · field_simp

/-- **Four QCI Dimensional Partitions, Zitterbewegung-to-Hubble Identity, and Macroscopic Action
Scale** (`prop:qci_alpha_bridge`, `prop:large_numbers_vacuum_catastrophe`,
Eqs.~\eqref{eq:qci_fundamental}--\eqref{eq:zitter_hubble_bridge}):
Under the holographic bridge `r_e_holo³ = ℓ_P² R_H*`:
1. Four dimensional partitions: `ℏ G = H_0* c² r_e_holo³`, `c² H_0* = L_P/(2 M_H*)`,
   `c² r_e_holo³ = ℏ G t_H*`, and `H_0* r_e_holo³ = Φ_vac = ℓ_P² c`.
2. Zitterbewegung-to-Hubble ratio: `ω_Z / H_0* = 2 k_holo α_fs N_holo = 2 / ε_H`.
3. Macroscopic cosmological action scale: `S_Λ* / ℏ = c³/(G Λ_dS* ℏ) = (1/3) N_holo³`. -/
theorem qci_four_partitions_zitterbewegung_and_action_scale
    {ℏ c G m_e α_fs k_holo : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) (hme : 0 < m_e) (hα : 0 < α_fs) (hk : 0 < k_holo) :
    let lP := Real.sqrt (ℏ * G / c ^ 3)
    let Phi_vac := lP ^ 2 * c
    let lC := ℏ / (m_e * c)
    let re_holo := k_holo * α_fs * lC
    let RH := re_holo ^ 3 / lP ^ 2
    let H0 := c / RH
    let tH := 1 / H0
    let MH := c ^ 3 / (2 * G * H0)
    let LP := c ^ 5 / G
    let N_holo := re_holo ^ 2 / lP ^ 2
    let omega_Z := 2 * m_e * c ^ 2 / ℏ
    let eps_H := lC / RH
    let Lam_dS := 3 * H0 ^ 2 / c ^ 2
    let S_Lam := c ^ 3 / (G * Lam_dS)
    ℏ * G = H0 * c ^ 2 * re_holo ^ 3 ∧
      c ^ 2 * H0 = LP / (2 * MH) ∧
      c ^ 2 * re_holo ^ 3 = ℏ * G * tH ∧
      H0 * re_holo ^ 3 = Phi_vac ∧
      omega_Z / H0 = 2 * k_holo * α_fs * N_holo ∧
      omega_Z / H0 = 2 / eps_H ∧
      S_Lam / ℏ = (1 / 3 : ℝ) * N_holo ^ 3 := by
  dsimp only
  have hlP_pos : 0 < Real.sqrt (ℏ * G / c ^ 3) := by positivity
  have hlP_sq : (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (by positivity)
  have hre_pos : 0 < k_holo * α_fs * (ℏ / (m_e * c)) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; rw [hlP_sq]; field_simp
  · field_simp
  · field_simp; rw [hlP_sq]; field_simp
  · field_simp
  · field_simp
  · field_simp
  · rw [hlP_sq]
    field_simp

end SGM.Horizons

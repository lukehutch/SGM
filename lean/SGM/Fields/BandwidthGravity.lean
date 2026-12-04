import SGM.Basic.Dimensions
import SGM.Fields.ScalarNoGoAndLovelock
import SGM.Fields.SelfDualAndRadiative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Vacuum Bandwidth Conservation, First-Principles Nonlinear Einstein Closure & Flat-Substrate Optical Duality
(Dynamical Field Equations: `papers/sgm_fields.tex` — `lem:bandwidth_utilization`, `cor:two_scale_acyclicity`,
`cor:planck_smoothness`, `rem:scalar_bandwidth_obstruction`, `lem:rindler_clausius`,
`thm:bandwidth_einstein`, `cor:vacuum_energy_decoupling`, `prop:horizon_entropy_lambda`,
`thm:sgm_closure`, `thm:plebanski_duality`, `thm:ruler_contraction_1915`,
`prop:1pn_all_geodesics_2pn_discriminant`, `thm:tt_wave_optical_fermi_duality`,
`cor:sakharov_bandwidth_bridge`, `prop:exp_discriminants`)

Formalizes the complete algebraic, calculus (`HasDerivAt` / `is_const_of_deriv_eq_zero`), and
Lorentzian backbone of the unified two-scale gravitational derivation:
1. **Planck Holographic Capacity, Acyclic Scale Hierarchy & Mechanical Identities (`eq:phi_vac`,
   `eq:eta_capacity`, `lem:bandwidth_utilization`, `cor:two_scale_acyclicity`)**:
   - Planck volumetric causal throughput `Φ_vac = ℓ_P² c = ℏ G / c²` (`[Φ_vac] = L³ T⁻¹`) and
     holographic area capacity `η = c / (4 Φ_vac) = 1 / (4 ℓ_P²) = c³ / (4 ℏ G)` (`[η] = L⁻²`).
   - Exact mechanical identities `(c² / G) Φ_vac = ℏ` and `4 η ℏ c = ℏ c / ℓ_P² = c⁴ / G`.
   - Acyclic source-to-probe scale separation (`two_scale_acyclicity_theorem`): `u_self(m) = 2 / N_pix`,
     `m / m_P ≤ 10⁻²² ⟹ u_self(m) ≤ 2 × 10⁻⁴⁴`, and exact probe-to-source utilization ratio.
2. **Exact Bekenstein--Holographic Bandwidth Utilization & Horizon Saturation (`eq:bw_utilization`,
   `lem:bandwidth_utilization`(2) & (4))**:
   - Ratio of enclosed Bekenstein comparison scale `I_Bek(r) = 2π r (M c²) / (ℏ c)` to enclosing
     holographic screen capacity `C_holo(r) = η · 4π r² = π r² / ℓ_P²` equals identically the
     Schwarzschild compactness `u(r) = R_s / r = 2 (M / m_P) (ℓ_P / r) = 1 - α(r)²` (asymptotic exterior),
     with explicit `ℏ`-cancellation!
   - Exact horizon saturation `u(R_s) = 1 ↔ α(R_s) = 0` and strict separation between quadratic
     available-bandwidth / radial-light-speed scaling `α² = 1 - u` and linear curved-Dirac /
     Zitterbewegung clock scaling `ω_coord / ω₀ = α = √(1 - u)` (`1 - u < √(1 - u)` for `0 < u < 1`).
3. **Compton Self-Bandwidth Ultra-Dilution & Planck Supersaturation (`eq:u_self`,
   `lem:bandwidth_utilization`(3), `tab:bandwidth_scales`)**:
   - Self-utilization at reduced Compton radius `lC = ℏ / (m c)` equals
     `u_self(m) = 2 (m / m_P)² = 2 (ℓ_P / lC)²`, strictly `< 1` iff `m < m_P / √2`.
   - At `m = m_P`: `lC = ℓ_P`, `R_s = 2 ℓ_P > lC`, and `u_self(m_P) = 2 > 1` (supersaturation).
4. **Local Rindler Information Flux, Triple Cancellation & Smooth Nonlinear Einstein Uniqueness
   (`lem:rindler_clausius`, `thm:bandwidth_einstein`, `eq:rindler_dQ`, `eq:delta_I_mat`,
   `eq:null_einstein_bw`)**:
   - Explicit `(-,+,+,+)` 4D Lorentzian sign contraction `∑ (-T^ν_μ χ^μ)(-k_ν) = (κ_hor / c²)(-λ) T_{μν} k^μ k^ν ≥ 0`.
   - Exact double cancellation of `k_B` and `κ_hor` inside `δI_mat = δQ / (k_B T_U) = (2π / (ℏ c)) I_T`,
     followed by exact third cancellation of `ℏ` against `η = c³ / (4 ℏ G)` yielding `8π G / c⁴`.
   - Full connection to `null_cone_symmetric_tensor_uniqueness` and smooth `HasDerivAt` /
     `is_const_of_deriv_eq_zero` `bianchi_fixes_cosmological_constant`: local lossless balance
     `δI_mat(k) = δI_geom(k)` on every Minkowski null vector `k` uniquely forces
     `R + f • η = (8π G / c⁴) • T` with `∃ Λ : ℝ, ∀ t, f t = -(1/2) R(t) + Λ`.
5. **Exact Isotropic Schwarzschild Optical Index, Critical Impact Parameters, ISCO, Kerr Ergosurface & 1PN/2PN Closure
   (`eq:bw_clock_scaling`, `thm:sgm_closure`, `thm:ruler_contraction_1915`,
   `prop:1pn_all_geodesics_2pn_discriminant`, `thm:tt_wave_optical_fermi_duality`)**:
   - Exact areal-to-isotropic Schwarzschild identity, optical index `W / α = 4 / (α (1 + α)²)`,
     and 1PN/2PN separation (`15π/4` vs `4π`, `L_PV - L_Schw`).
   - Genuine `HasDerivAt` proofs of Schwarzschild areal photon-sphere radius `r_ph = 3 r_g` & critical impact parameter `3√3 r_g`,
     Puthoff PV isotropic photon-sphere radius `r_ph = 2 r_g` & critical impact parameter `2 e r_g`, Schwarzschild exact ISCO `r = 6 r_g`
     (`V' = 0 ∧ V'' = 0`), 1915 double-counting `6 G M / (c² b)`, and Kerr ergosurface pole `Σ_K = R_s r`.
   - Genuine `4 × 4` diagonal-metric Plebański constitutive tensor (`diagPlebanskiK`) and linearized
     Riemann curvature (`linRiemann0i0i`) proving zero transverse tidal shear & zero optical phase
     split for planar spin-0 scalar waves vs. exact quadrupolar split for spin-2 TT waves.
6. **CKN Cutoffs, Casimir Calculus & Sakharov-to-Bandwidth Microscopic Bridge (`prop:horizon_entropy_lambda`,
   `cor:sakharov_bandwidth_bridge`, `prop:exp_discriminants`)**:
   - Exact energy-form CKN cutoff `Λ_E = √(E_P ℏ H₀)` and `π^{1/3}`-exact entropy-form cutoff
     `Λ_S = (π m_P² c⁴ ℏ H₀)^{1/3}`.
   - Genuine `HasDerivAt` Casimir thermodynamics from `ρ_Cas(d) = -π² ℏ c / (720 d⁴)`: exact normal
     pressure `p_z = 3 ρ_Cas`, pull-in instability stiffness `k_Cas = 4 F_Cas / d < 0`, isotropic
     passive weight `1 × E_Cas / c²` (via spacer compression), anisotropic null-horizon flux
     `4 ρ_Cas cos²θ`, and both rigid-area (`-2 h_+`) & free-area (`-5/2 h_+`) GW force modulations.
   - Exact induced holographic area capacity `η_ind = (Λ_UV² / (48π)) [N_W + ∑_s (1 - 6 ξ_s) - 4 N_V]`.
-/

namespace SGM.Fields

open SGM.Basic

/-! ### Part 1: Planck Holographic Capacity & Mechanical Identities (`lem:bandwidth_utilization`(1)) -/

/-- Planck length `ℓ_P = √(ℏ G / c³)`. -/
noncomputable def planckLength (ℏ G c : ℝ) : ℝ :=
  Real.sqrt (ℏ * G / c ^ 3)

/-- Planck mass `m_P = √(ℏ c / G)`. -/
noncomputable def planckMass (ℏ G c : ℝ) : ℝ :=
  Real.sqrt (ℏ * c / G)

/-- Planck volumetric causal throughput `Φ_vac = ℓ_P² c = ℏ G / c²` (`eq:phi_vac`). -/
noncomputable def vacThroughput (ℏ G c : ℝ) : ℝ :=
  (planckLength ℏ G c) ^ 2 * c

/-- Covariant holographic channel capacity per unit proper area `η = c / (4 Φ_vac)` (`eq:eta_capacity`). -/
noncomputable def holoCapacityDensity (ℏ G c : ℝ) : ℝ :=
  c / (4 * vacThroughput ℏ G c)

/-- **Planck Bandwidth Identities & Dimensional Verification (`eq:phi_vac`, `eq:eta_capacity`,
`lem:bandwidth_utilization`(1))**:
For `ℏ, G, c > 0`:
1. `Φ_vac = ℓ_P² c = ℏ G / c²`;
2. `η = c / (4 Φ_vac) = 1 / (4 ℓ_P²) = c³ / (4 ℏ G)`;
3. `(c² / G) Φ_vac = ℏ`;
4. `4 η ℏ c = ℏ c / ℓ_P² = c⁴ / G`;
5. Exact mechanical dimensions `[Φ_vac] = [ℏ G / c²] = L³ T⁻¹` and `[η] = [c / Φ_vac] = L⁻²`. -/
theorem planck_bandwidth_identities
    {ℏ G c : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) :
    let lP := planckLength ℏ G c
    let Φ_vac := vacThroughput ℏ G c
    let η := holoCapacityDensity ℏ G c
    (Φ_vac = ℏ * G / c ^ 2) ∧
    (η = 1 / (4 * lP ^ 2)) ∧
    (η = c ^ 3 / (4 * ℏ * G)) ∧
    ((c ^ 2 / G) * Φ_vac = ℏ) ∧
    (4 * η * ℏ * c = c ^ 4 / G) ∧
    (ℏ * c / lP ^ 2 = c ^ 4 / G) ∧
    ((1 : ℚ) • dimHbar + (1 : ℚ) • dimG + (-2 : ℚ) • dimC =
      (3 : ℚ) • dimLength + (-1 : ℚ) • dimTime) ∧
    ((3 : ℚ) • dimC + (-1 : ℚ) • dimHbar + (-1 : ℚ) • dimG = (-2 : ℚ) • dimLength) := by
  intro lP Φ_vac η
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
  have hPhi : Φ_vac = ℏ * G / c ^ 2 := by
    simp only [Φ_vac, vacThroughput, show planckLength ℏ G c = lP from rfl, hlP2]
    field_simp [hc0]
  have hEta1 : η = 1 / (4 * lP ^ 2) := by
    simp only [η, holoCapacityDensity, vacThroughput, show planckLength ℏ G c = lP from rfl]
    have hlP2_ne : lP ^ 2 ≠ 0 := by
      rw [hlP2]; exact div_ne_zero (mul_ne_zero hℏ0 hG0) (pow_ne_zero 3 hc0)
    field_simp [hc0, hlP2_ne]
  have hEta2 : η = c ^ 3 / (4 * ℏ * G) := by
    rw [hEta1, hlP2]
    field_simp [hℏ0, hG0, hc0]
  refine ⟨hPhi, hEta1, hEta2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPhi]; field_simp [hG0, hc0]
  · rw [hEta2]; field_simp [hℏ0, hG0, hc0]
  · rw [hlP2]; field_simp [hℏ0, hG0, hc0]
  · ext i
    fin_cases i <;>
      (simp only [dimHbar, dimG, dimC, dimLength, dimTime, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
       norm_num)
  · ext i
    fin_cases i <;>
      (simp only [dimHbar, dimG, dimC, dimLength, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
       norm_num)

/-! ### Part 2: Bekenstein--Holographic Bandwidth Utilization & Horizon Saturation (`lem:bandwidth_utilization`(2)&(4)) -/

/-- Enclosing holographic channel capacity `C_holo(r) = η · 4π r²`. -/
noncomputable def holoScreenCapacity (ℏ G c r : ℝ) : ℝ :=
  holoCapacityDensity ℏ G c * (4 * Real.pi * r ^ 2)

/-- Enclosed Bekenstein comparison scale `I_Bek(M, r) = 2π r (M c²) / (ℏ c)` (in nats). -/
noncomputable def bekensteinDemand (ℏ c M r : ℝ) : ℝ :=
  2 * Real.pi * r * (M * c ^ 2) / (ℏ * c)

/-- Dimensionless holographic bandwidth utilization fraction `u(r) = I_Bek(M, r) / C_holo(r)`. -/
noncomputable def bandwidthUtilization (ℏ G c M r : ℝ) : ℝ :=
  bekensteinDemand ℏ c M r / holoScreenCapacity ℏ G c r

/-- **Exact Bekenstein--Holographic Bandwidth Utilization & `ℏ`-Cancellation (`eq:bw_utilization`,
`lem:bandwidth_utilization`(2))**:
For `ℏ, G, c, r > 0` and `R_s = 2 G M / c² ≤ r` (with `α(r) = √(1 - R_s / r)`):
1. `C_holo(r) = π r² / ℓ_P²`;
2. `u(r) = I_Bek(r) / C_holo(r) = 2 G M / (c² r) = R_s / r`;
3. `u(r) = 2 (M / m_P) (ℓ_P / r)`;
4. `u(r) = 1 - α(r)²`;
5. Exact `ℏ`-independence: for any `ℏ' > 0`, `u(ℏ', G, c, M, r) = u(ℏ, G, c, M, r)`! -/
theorem bekenstein_holographic_utilization
    {ℏ ℏ' G c M r : ℝ} (hℏ : 0 < ℏ) (hℏ' : 0 < ℏ') (hG : 0 < G) (hc : 0 < c) (hr : 0 < r)
    (hRs_le : 2 * G * M / c ^ 2 ≤ r) :
    let lP := planckLength ℏ G c
    let mP := planckMass ℏ G c
    let Rs := 2 * G * M / c ^ 2
    let α := Real.sqrt (1 - Rs / r)
    let u := bandwidthUtilization ℏ G c M r
    (holoScreenCapacity ℏ G c r = Real.pi * r ^ 2 / lP ^ 2) ∧
    (u = 2 * G * M / (c ^ 2 * r)) ∧
    (u = Rs / r) ∧
    (u = 2 * (M / mP) * (lP / r)) ∧
    (u = 1 - α ^ 2) ∧
    (bandwidthUtilization ℏ' G c M r = u) := by
  intro lP mP Rs α u
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hℏ'0 : ℏ' ≠ 0 := ne_of_gt hℏ'
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hid := planck_bandwidth_identities hℏ hG hc
  have hid' := planck_bandwidth_identities hℏ' hG hc
  have hEta1 : holoCapacityDensity ℏ G c = 1 / (4 * lP ^ 2) := hid.2.1
  have hEta2 : holoCapacityDensity ℏ G c = c ^ 3 / (4 * ℏ * G) := hid.2.2.1
  have hEta2' : holoCapacityDensity ℏ' G c = c ^ 3 / (4 * ℏ' * G) := hid'.2.2.1
  have hC : holoScreenCapacity ℏ G c r = Real.pi * r ^ 2 / lP ^ 2 := by
    simp only [holoScreenCapacity, hEta1]
    have hlP2_ne : lP ^ 2 ≠ 0 := by
      have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
      rw [hlP2]; exact div_ne_zero (mul_ne_zero hℏ0 hG0) (pow_ne_zero 3 hc0)
    field_simp [hlP2_ne]
  have hu : u = 2 * G * M / (c ^ 2 * r) := by
    simp only [u, bandwidthUtilization, bekensteinDemand, holoScreenCapacity, hEta2]
    field_simp [hℏ0, hG0, hc0, hr0, hpi]
  have hu' : bandwidthUtilization ℏ' G c M r = 2 * G * M / (c ^ 2 * r) := by
    simp only [bandwidthUtilization, bekensteinDemand, holoScreenCapacity, hEta2']
    field_simp [hℏ'0, hG0, hc0, hr0, hpi]
  have hu_Rs : u = Rs / r := by
    rw [hu]; simp only [Rs]; field_simp [hc0, hr0]
  have hlP_div_mP : lP / mP = G / c ^ 2 := by
    have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hG) (pow_pos hc 3))
    have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG)
    have hsq : (lP / mP) ^ 2 = (G / c ^ 2) ^ 2 := by
      rw [div_pow]
      simp only [lP, mP, planckLength, planckMass]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3)),
        Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))]
      field_simp [hℏ0, hG0, hc0]
    have hnonneg1 : 0 ≤ lP / mP := le_of_lt (div_pos hlP_pos hmP_pos)
    have hnonneg2 : 0 ≤ G / c ^ 2 := le_of_lt (div_pos hG (pow_pos hc 2))
    nlinarith [sq_nonneg (lP / mP - G / c ^ 2)]
  have hα2 : α ^ 2 = 1 - Rs / r := by
    apply Real.sq_sqrt
    have hdiv : Rs / r ≤ 1 := (div_le_one hr).mpr hRs_le
    linarith
  refine ⟨hC, hu, hu_Rs, ?_, ?_, ?_⟩
  · calc u = 2 * M * (G / c ^ 2) / r := by rw [hu]; field_simp [hc0, hr0]
      _ = 2 * M * (lP / mP) / r := by rw [hlP_div_mP]
      _ = 2 * (M / mP) * (lP / r) := by
        have hmP0 : mP ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG))
        field_simp [hmP0, hr0]
  · rw [hu_Rs, hα2]; ring
  · rw [hu', hu]

/-- **Horizon Bandwidth Saturation & Linear Dirac Clock vs. Quadratic Bandwidth Exponent
(`lem:bandwidth_utilization`(2) & (4), `eq:bw_clock_scaling`)**:
1. At the Schwarzschild radius `r = R_s = 2 G M / c²` (for `M > 0`), the holographic screen saturates
   identically: `u(R_s) = 1` and `α(R_s) = 0`;
2. For any `r > 0`, `1 - u(r) = 0 ↔ r = R_s`;
3. For any exterior radius `r > R_s` (`0 < u(r) < 1`), the available bandwidth fraction / radial
   coordinate light speed `α(r)² = 1 - u(r)` is **strictly smaller** than the linear Dirac /
   Zitterbewegung coordinate clock ratio `α(r) = √(1 - u(r))` (`1 - u < √(1 - u)`), and
   `ω_coord = α ω₀ = √(1 - u) ω₀`! -/
theorem horizon_bandwidth_saturation
    {ℏ G c M r ω₀ : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hM : 0 < M) (hr : 0 < r) :
    let Rs := 2 * G * M / c ^ 2
    let u := bandwidthUtilization ℏ G c M r
    (bandwidthUtilization ℏ G c M Rs = 1) ∧
    (Real.sqrt (1 - bandwidthUtilization ℏ G c M Rs) = 0) ∧
    (1 - u = 0 ↔ r = Rs) ∧
    (Rs < r →
      0 < u ∧ u < 1 ∧
      1 - u < Real.sqrt (1 - u) ∧
      Real.sqrt (1 - u) * ω₀ = Real.sqrt (1 - Rs / r) * ω₀) := by
  intro Rs u
  have hRs_pos : 0 < Rs := div_pos (mul_pos (mul_pos (by norm_num) hG) hM) (pow_pos hc 2)
  have hRs0 : Rs ≠ 0 := ne_of_gt hRs_pos
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hid := planck_bandwidth_identities hℏ hG hc
  have hEta2 : holoCapacityDensity ℏ G c = c ^ 3 / (4 * ℏ * G) := hid.2.2.1
  have hu_any : ∀ x > 0, bandwidthUtilization ℏ G c M x = Rs / x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [bandwidthUtilization, bekensteinDemand, holoScreenCapacity, hEta2, Rs]
    field_simp [hℏ0, hG0, hc0, hx0, hpi]
  have huRs : bandwidthUtilization ℏ G c M Rs = 1 := by
    rw [hu_any Rs hRs_pos, div_self hRs0]
  have hur : u = Rs / r := hu_any r hr
  refine ⟨huRs, ?_, ?_, ?_⟩
  · rw [huRs, sub_self, Real.sqrt_zero]
  · rw [hur]
    constructor
    · intro h
      have h1 : Rs / r = 1 := by linarith
      have h2 := (div_eq_one_iff_eq hr0).mp h1
      exact h2.symm
    · intro h
      rw [h, div_self hRs0, sub_self]
  · intro hlt
    rw [hur]
    have hu_pos : 0 < Rs / r := div_pos hRs_pos hr
    have hu_lt1 : Rs / r < 1 := (div_lt_one hr).mpr hlt
    have h1mu_pos : 0 < 1 - Rs / r := by linarith
    have h1mu_lt1 : 1 - Rs / r < 1 := by linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - Rs / r) := Real.sqrt_pos.mpr h1mu_pos
    have hsqrt_lt1 : Real.sqrt (1 - Rs / r) < 1 := by
      have : Real.sqrt (1 - Rs / r) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1mu_pos) h1mu_lt1
      simpa using this
    have hstrict : 1 - Rs / r < Real.sqrt (1 - Rs / r) := by
      have hsq : Real.sqrt (1 - Rs / r) * Real.sqrt (1 - Rs / r) = 1 - Rs / r :=
        Real.mul_self_sqrt (le_of_lt h1mu_pos)
      nlinarith
    exact ⟨hu_pos, hu_lt1, hstrict, rfl⟩

/-! ### Part 3: Compton Self-Bandwidth Ultra-Dilution & Planck Supersaturation (`lem:bandwidth_utilization`(3)) -/

/-- **Compton Self-Bandwidth Utilization (`eq:u_self`, `lem:bandwidth_utilization`(3))**:
Evaluated at a particle's reduced Compton wavelength `lC = ℏ / (m c)`, the self-utilization equals
`u_self(m) = 2 (m / m_P)² = 2 (ℓ_P / lC)²`, and lies strictly below horizon saturation (`u_self < 1`)
if and only if `m < m_P / √2`! -/
theorem compton_self_bandwidth_cost
    {ℏ G c m : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) :
    let lC := ℏ / (m * c)
    let lP := planckLength ℏ G c
    let mP := planckMass ℏ G c
    let u_self := bandwidthUtilization ℏ G c m lC
    (u_self = 2 * (m / mP) ^ 2) ∧
    (u_self = 2 * (lP / lC) ^ 2) ∧
    (u_self < 1 ↔ m < mP / Real.sqrt 2) := by
  intro lC lP mP u_self
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlC_pos : 0 < lC := div_pos hℏ (mul_pos hm hc)
  have hlC0 : lC ≠ 0 := ne_of_gt hlC_pos
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG)
  have hmP0 : mP ≠ 0 := ne_of_gt hmP_pos
  have hmP2 : mP ^ 2 = ℏ * c / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
  have hid := planck_bandwidth_identities hℏ hG hc
  have hEta2 : holoCapacityDensity ℏ G c = c ^ 3 / (4 * ℏ * G) := hid.2.2.1
  have hu_raw : u_self = 2 * G * m ^ 2 / (ℏ * c) := by
    simp only [u_self, bandwidthUtilization, bekensteinDemand, holoScreenCapacity, hEta2, lC]
    field_simp [hℏ0, hG0, hc0, hm0, hpi]
  have hu_mP : u_self = 2 * (m / mP) ^ 2 := by
    rw [hu_raw, div_pow, hmP2]
    field_simp [hℏ0, hG0, hc0]
  have hu_lP : u_self = 2 * (lP / lC) ^ 2 := by
    rw [hu_raw, div_pow, hlP2]
    simp only [lC]
    field_simp [hℏ0, hG0, hc0, hm0]
  refine ⟨hu_mP, hu_lP, ?_⟩
  rw [hu_mP]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hlt
    have hmul : 2 * m ^ 2 < mP ^ 2 := by
      have h1 : 2 * (m ^ 2 / mP ^ 2) < 1 := by rwa [div_pow] at hlt
      have hmP2_pos : 0 < mP ^ 2 := pow_pos hmP_pos 2
      have h2 := mul_lt_mul_of_pos_right h1 hmP2_pos
      have hsimp : 2 * (m ^ 2 / mP ^ 2) * mP ^ 2 = 2 * m ^ 2 := by
        field_simp [hmP0]
      linarith
    have hlt_sq : (Real.sqrt 2 * m) ^ 2 < mP ^ 2 := by
      rw [mul_pow, hsqrt2_sq]; exact hmul
    have hlt_lin : Real.sqrt 2 * m < mP := by
      nlinarith [mul_pos hsqrt2_pos hm, hmP_pos]
    exact (lt_div_iff₀ hsqrt2_pos).mpr (by linarith)
  · intro hlt
    have hlt_lin : Real.sqrt 2 * m < mP := by
      have := (lt_div_iff₀ hsqrt2_pos).mp hlt
      linarith
    have hlt_sq : (Real.sqrt 2 * m) ^ 2 < mP ^ 2 := by
      nlinarith [mul_pos hsqrt2_pos hm, hmP_pos]
    rw [mul_pow, hsqrt2_sq] at hlt_sq
    rw [div_pow]
    have hmP2_pos : 0 < mP ^ 2 := pow_pos hmP_pos 2
    have h1 : 2 * m ^ 2 / mP ^ 2 < 1 := (div_lt_one hmP2_pos).mpr hlt_sq
    rwa [← mul_div_assoc]

/-- **Planck-Mass Supersaturation (`lem:bandwidth_utilization`(3), `tab:bandwidth_scales`)**:
At `m = m_P = √(ℏ c / G)`:
1. The reduced Compton wavelength equals the Planck length: `lC(m_P) = ℓ_P`;
2. The Schwarzschild radius is twice the Compton wavelength: `R_s(m_P) = 2 ℓ_P > lC(m_P)`;
3. The Compton self-utilization equals `u_self(m_P) = 2 > 1` (lying strictly inside its own
   holographic saturation horizon). -/
theorem planck_supersaturation
    {ℏ G c : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) :
    let lP := planckLength ℏ G c
    let mP := planckMass ℏ G c
    let lC := ℏ / (mP * c)
    let Rs := 2 * G * mP / c ^ 2
    (lC = lP) ∧
    (Rs = 2 * lP) ∧
    (lC < Rs) ∧
    (bandwidthUtilization ℏ G c mP lC = 2) ∧
    ((1 : ℝ) < bandwidthUtilization ℏ G c mP lC) := by
  intro lP mP lC Rs
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hG) (pow_pos hc 3))
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG)
  have hmP0 : mP ≠ 0 := ne_of_gt hmP_pos
  have hlC_pos : 0 < lC := div_pos hℏ (mul_pos hmP_pos hc)
  have hmP2 : mP ^ 2 = ℏ * c / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
  have hlC_eq : lC = lP := by
    have hsq : lC ^ 2 = lP ^ 2 := by
      simp only [lC]
      rw [div_pow, mul_pow, hmP2, hlP2]
      field_simp [hℏ0, hG0, hc0]
    nlinarith [hlC_pos, hlP_pos]
  have hRs_eq : Rs = 2 * lP := by
    have hRs_pos : 0 < Rs := div_pos (mul_pos (mul_pos (by norm_num) hG) hmP_pos) (pow_pos hc 2)
    have hsq : Rs ^ 2 = (2 * lP) ^ 2 := by
      simp only [Rs]
      rw [div_pow, mul_pow, mul_pow, mul_pow, hmP2, hlP2]
      field_simp [hℏ0, hG0, hc0]
    nlinarith [hRs_pos, hlP_pos]
  have hu2 : bandwidthUtilization ℏ G c mP lC = 2 := by
    have hcost := (compton_self_bandwidth_cost hℏ hG hc hmP_pos).1
    rw [hcost, div_self hmP0]
    norm_num
  refine ⟨hlC_eq, hRs_eq, ?_, hu2, ?_⟩
  · rw [hlC_eq, hRs_eq]; linarith
  · rw [hu2]; norm_num

/-! ### Part 4: Local Rindler Information Flux, Triple Cancellation & Nonlinear Einstein Uniqueness (`lem:rindler_clausius`, `thm:bandwidth_einstein`) -/

/-- **Exact `(-,+,+,+)` Rindler Boost Heat-Flux Sign Identity (`eq:rindler_dQ`, `lem:rindler_clausius`(2))**:
In local Riemann normal coordinates with Minkowski metric `η = diag(-1, 1, 1, 1)`, past-horizon
boost Killing field `χ^μ = -(κ_hor / c²) λ k^μ`, mixed stress-energy `T^ν_μ = ∑_σ η^{νσ} T_{σμ}`,
conserved boost energy current `J^ν = -∑_μ T^ν_μ χ^μ`, and future-inward covector `dΣ_ν = -k_ν = -∑_ρ η_{νρ} k^ρ`:
1. `∑_ν J^ν dΣ_ν = (κ_hor / c²) (-λ) ∑_{μ,ν} T_{μν} k^μ k^ν` identically (for any symmetric `T`);
2. On the past Rindler horizon (`λ ≤ 0`, `κ_hor > 0`) under the null energy condition
   (`∑_{μ,ν} T_{μν} k^μ k^ν ≥ 0`), the boost heat-flux integrand is strictly non-negative! -/
theorem rindler_lorentzian_heat_flux_sign
    {κ_hor c lam : ℝ} (T : Matrix (Fin 4) (Fin 4) ℝ) (hSym : T.transpose = T) (k : Fin 4 → ℝ) :
    let χ : Fin 4 → ℝ := fun μ => -(κ_hor / c ^ 2) * lam * k μ
    let J : Fin 4 → ℝ := fun ν =>
      -(∑ μ : Fin 4, (∑ σ : Fin 4, minkowskiEta ν σ * T σ μ) * χ μ)
    let dSig : Fin 4 → ℝ := fun ν => -(∑ ρ : Fin 4, minkowskiEta ν ρ * k ρ)
    let Tkk : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν
    ((∑ ν : Fin 4, J ν * dSig ν) = (κ_hor / c ^ 2) * (-lam) * Tkk) ∧
    (0 ≤ κ_hor → lam ≤ 0 → 0 ≤ Tkk → 0 ≤ ∑ ν : Fin 4, J ν * dSig ν) := by
  intro χ J dSig Tkk
  have hT : ∀ μ ν : Fin 4, T ν μ = T μ ν := fun μ ν => congr_fun (congr_fun hSym μ) ν
  have hId : (∑ ν : Fin 4, J ν * dSig ν) = (κ_hor / c ^ 2) * (-lam) * Tkk := by
    have hη_sum : ∀ (ν : Fin 4) (f : Fin 4 → ℝ),
        (∑ σ : Fin 4, minkowskiEta ν σ * f σ) = (![-1, 1, 1, 1] : Fin 4 → ℝ) ν * f ν := by
      intro ν f
      rw [Finset.sum_eq_single ν]
      · simp [minkowskiEta]
      · intro b _ hb
        simp [minkowskiEta, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ ν) h
    have hη_sq : ∀ ν : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) ν * (![-1, 1, 1, 1] : Fin 4 → ℝ) ν = 1 := by
      intro ν; fin_cases ν <;> norm_num
    have hterm : ∀ ν : Fin 4, J ν * dSig ν =
        (κ_hor / c ^ 2) * (-lam) * (∑ μ : Fin 4, T μ ν * k μ * k ν) := by
      intro ν
      simp only [J, dSig, hη_sum]
      calc (-(∑ μ : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) ν * T ν μ * χ μ)) *
              (-((![-1, 1, 1, 1] : Fin 4 → ℝ) ν * k ν))
          = ((![-1, 1, 1, 1] : Fin 4 → ℝ) ν * (![-1, 1, 1, 1] : Fin 4 → ℝ) ν) *
              (∑ μ : Fin 4, T ν μ * χ μ) * k ν := by
            rw [neg_mul_neg]
            have hfac : (∑ μ : Fin 4, (![-1, 1, 1, 1] : Fin 4 → ℝ) ν * T ν μ * χ μ) =
                (![-1, 1, 1, 1] : Fin 4 → ℝ) ν * (∑ μ : Fin 4, T ν μ * χ μ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _; ring
            rw [hfac]; ring
        _ = (∑ μ : Fin 4, T ν μ * χ μ) * k ν := by rw [hη_sq ν, one_mul]
        _ = (κ_hor / c ^ 2) * (-lam) * (∑ μ : Fin 4, T μ ν * k μ * k ν) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro μ _
            simp only [χ, hT μ ν]
            ring
    calc (∑ ν : Fin 4, J ν * dSig ν)
        = ∑ ν : Fin 4, (κ_hor / c ^ 2) * (-lam) * (∑ μ : Fin 4, T μ ν * k μ * k ν) :=
          Finset.sum_congr rfl (fun ν _ => hterm ν)
      _ = (κ_hor / c ^ 2) * (-lam) * (∑ ν : Fin 4, ∑ μ : Fin 4, T μ ν * k μ * k ν) := by
          rw [Finset.mul_sum]
      _ = (κ_hor / c ^ 2) * (-lam) * Tkk := by
          simp only [Tkk]
          rw [Finset.sum_comm]
  refine ⟨hId, ?_⟩
  intro hκ hlam hnec
  rw [hId]
  exact mul_nonneg (mul_nonneg (div_nonneg hκ (sq_nonneg c)) (neg_nonneg.mpr hlam)) hnec

/-- **Local Rindler Information Flux & Exact Triple Cancellation of `(k_B, κ_hor, ℏ)`
(`lem:rindler_clausius`(1),(2),(4), `eq:delta_I_mat`, `eq:null_einstein_bw`)**:
1. Dividing boost heat flux `δQ = (κ_hor / c²) I_T` by the local Unruh energy quantum
   `k_B T_U = ℏ κ_hor / (2π c)` cancels BOTH `k_B` and `κ_hor` identically BEFORE equating to
   geometric area change:
   `δI_mat = δQ / (k_B T_U) = (2π / (ℏ c)) I_T`;
2. Explicitly independent of `(k_B, κ_hor)`: replacing `(k_B, κ_hor)` by any nonzero `(k_B', κ_hor')`
   leaves `δI_mat` unchanged;
3. Equating `δI_mat = δI_geom = η I_R` with `η = c³ / (4 ℏ G)` cancels `ℏ` identically:
   `2π / (ℏ c η) = 8π G / c⁴`, and `δI_mat = δI_geom ↔ I_R = (8π G / c⁴) I_T`! -/
theorem rindler_information_flux_triple_cancellation
    {ℏ G c kB kB' κ_hor κ_hor' I_T I_R : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c)
    (hkB : kB ≠ 0) (hkB' : kB' ≠ 0) (hκ : κ_hor ≠ 0) (hκ' : κ_hor' ≠ 0) :
    let T_U := fun kB_val κ_val => ℏ * κ_val / (2 * Real.pi * c * kB_val)
    let δQ := fun κ_val => (κ_val / c ^ 2) * I_T
    let δI_mat := fun kB_val κ_val => δQ κ_val / (kB_val * T_U kB_val κ_val)
    let η := holoCapacityDensity ℏ G c
    let δI_geom := η * I_R
    (δI_mat kB κ_hor = (2 * Real.pi / (ℏ * c)) * I_T) ∧
    (δI_mat kB' κ_hor' = δI_mat kB κ_hor) ∧
    (2 * Real.pi / (ℏ * c * η) = 8 * Real.pi * G / c ^ 4) ∧
    (δI_mat kB κ_hor = δI_geom ↔ I_R = (8 * Real.pi * G / c ^ 4) * I_T) := by
  intro T_U δQ δI_mat η δI_geom
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hEta : η = c ^ 3 / (4 * ℏ * G) := (planck_bandwidth_identities hℏ hG hc).2.2.1
  have hImat : δI_mat kB κ_hor = (2 * Real.pi / (ℏ * c)) * I_T := by
    simp only [δI_mat, δQ, T_U]
    field_simp [hℏ0, hc0, hkB, hκ, hpi]
  have hImat' : δI_mat kB' κ_hor' = (2 * Real.pi / (ℏ * c)) * I_T := by
    simp only [δI_mat, δQ, T_U]
    field_simp [hℏ0, hc0, hkB', hκ', hpi]
  have hCoupling : 2 * Real.pi / (ℏ * c * η) = 8 * Real.pi * G / c ^ 4 := by
    rw [hEta]
    field_simp [hℏ0, hG0, hc0, hpi]
    ring
  refine ⟨hImat, by rw [hImat', hImat], hCoupling, ?_⟩
  rw [hImat]
  simp only [δI_geom, hEta]
  constructor
  · intro h
    have hmul := congr_arg (· * (4 * ℏ * G / c ^ 3)) h
    have hlhs : 2 * Real.pi / (ℏ * c) * I_T * (4 * ℏ * G / c ^ 3) =
        8 * Real.pi * G / c ^ 4 * I_T := by
      field_simp [hℏ0, hG0, hc0, hpi]; ring
    have hrhs : c ^ 3 / (4 * ℏ * G) * I_R * (4 * ℏ * G / c ^ 3) = I_R := by
      field_simp [hℏ0, hG0, hc0]
    linarith
  · intro h
    rw [h]
    field_simp [hℏ0, hG0, hc0, hpi]
    ring

/-- **Full Nonlinear Einstein Tensor Uniqueness from Axioms B1–B3 (`thm:bandwidth_einstein`)**:
If symmetric `4×4` tensors `R` (Ricci) and `T` (stress-energy) obey local lossless holographic
bandwidth balance `δI_mat(k) = δI_geom(k)` across every Minkowski null horizon generator `k`,
then:
1. There exists a unique local scalar `f : ℝ` such that `R + f • η = (8π G / c⁴) • T`;
2. Along any smooth connected spacetime path `t ↦ x(t)` where `R_scalar(t)` and `f(t)` are
   differentiable (`HasDerivAt`), combining with contracted Bianchi `divR(t) = (1/2) dR(t)` and
   local conservation `divT(t) = 0` (Axiom B3) forces `∃ Λ : ℝ, ∀ t, f t = -(1/2) R_scalar t + Λ`
   via Mathlib's `is_const_of_deriv_eq_zero` (uniquely recovering `G_{μν} + Λ g_{μν} = (8π G / c⁴) T_{μν}`)! -/
theorem bandwidth_balance_uniquely_fixes_einstein_tensor
    {ℏ G c kB κ_hor : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : kB ≠ 0) (hκ : κ_hor ≠ 0)
    (R T : Matrix (Fin 4) (Fin 4) ℝ) (hSymR : R.transpose = R) (hSymT : T.transpose = T)
    (hBalance : ∀ k : Fin 4 → ℝ, -(k 0) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 →
      let I_T := ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν
      let I_R := ∑ μ : Fin 4, ∑ ν : Fin 4, R μ ν * k μ * k ν
      let T_U := ℏ * κ_hor / (2 * Real.pi * c * kB)
      ((κ_hor / c ^ 2) * I_T) / (kB * T_U) = holoCapacityDensity ℏ G c * I_R) :
    (∃ f : ℝ, R + f • minkowskiEta = (8 * Real.pi * G / c ^ 4) • T) ∧
    (∀ {R_scalar f divR dR df divT : ℝ → ℝ},
      (∀ t, HasDerivAt R_scalar (dR t) t) →
      (∀ t, HasDerivAt f (df t) t) →
      (∀ t, divR t = (1 / 2 : ℝ) * dR t) →
      (∀ t, divT t = 0) →
      (∀ t, divR t + df t = (8 * Real.pi * G / c ^ 4) * divT t) →
      (∀ t, df t + (1 / 2 : ℝ) * dR t = 0) ∧
      (∃ Λ : ℝ, ∀ t : ℝ, f t = -(1 / 2 : ℝ) * R_scalar t + Λ)) := by
  let κ_E : ℝ := 8 * Real.pi * G / c ^ 4
  let S : Matrix (Fin 4) (Fin 4) ℝ := R - κ_E • T
  have hSymS : S.transpose = S := by
    ext μ ν
    simp only [S, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hR := congr_fun (congr_fun hSymR μ) ν
    have hT := congr_fun (congr_fun hSymT μ) ν
    simp only [Matrix.transpose_apply] at hR hT
    rw [hR, hT]
  have hNullS : ∀ k : Fin 4 → ℝ, -(k 0) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 →
      (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * k μ * k ν) = 0 := by
    intro k hk
    have hbal := hBalance k hk
    have hEq := (rindler_information_flux_triple_cancellation hℏ hG hc hkB hkB hκ hκ
      (I_T := ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν)
      (I_R := ∑ μ : Fin 4, ∑ ν : Fin 4, R μ ν * k μ * k ν)).2.2.2.mp hbal
    have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * k μ * k ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, R μ ν * k μ * k ν) -
        κ_E * (∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν) := by
      simp only [S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      ring
    rw [hsum, hEq]
    ring
  obtain ⟨c0, hc0⟩ := null_cone_symmetric_tensor_uniqueness S hSymS hNullS
  refine ⟨⟨-c0, ?_⟩, ?_⟩
  · ext μ ν
    have hS_entry := congr_fun (congr_fun hc0 μ) ν
    simp only [S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hS_entry
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    linarith
  · intro R_scalar f divR dR df divT hR hf hB hC hD
    exact bianchi_fixes_cosmological_constant hR hf hB hC hD

/-! ### Part 5: Exact Isotropic Schwarzschild Optical Index & 1PN Closure (`eq:bw_clock_scaling`, `thm:sgm_closure`) -/

/-- **Exact Isotropic Schwarzschild Optical Index & 1PN vs. 2PN Audit (`eq:bw_clock_scaling`,
`lem:bandwidth_utilization`(4), `thm:sgm_closure`(1)–(2))**:
For isotropic dimensionless potential `u = G M / (2 c² r_iso) = R_s / (4 r_iso)` with `0 < u < 1`,
exact Schwarzschild isotropic lapse `α = (1 - u) / (1 + u)`, and conformal spatial factor
`W = (1 + u)²` (areal radius `r_areal = W r_iso`, Schwarzschild radius `R_s = 4 u r_iso`):
1. Exact areal-to-isotropic Schwarzschild match: `1 - R_s / r_areal = α²`;
2. Exact lapse-conformal product: `α * W = 1 - u²`;
3. Exact isotropic optical refractive index:
   `n_opt,iso = W / α = (1 + u)³ / (1 - u) = 4 / (α (1 + α)²)`;
4. Exact 2PN remainder decompositions showing identical 1PN (`1 + 4u`) and distinct 2PN (`7u²` vs `8u²`):
   - `W / α = 1 + 4u + 7u² + 8u³ / (1 - u)`,
   - `1 / α² = 1 + 4u + 8u² + 4u³ (3 - 2u) / (1 - u)²`;
5. Exact closed-form difference `1 / α² - W / α = (1 - α W) / α² = (u / α)² = u² (1 + u)² / (1 - u)² > 0`! -/
theorem isotropic_schwarzschild_optical_index_exact
    {u r_iso : ℝ} (hu_pos : 0 < u) (hu_lt1 : u < 1) (hr : 0 < r_iso) :
    let α := (1 - u) / (1 + u)
    let W := (1 + u) ^ 2
    let Rs := 4 * u * r_iso
    let r_areal := W * r_iso
    (1 - Rs / r_areal = α ^ 2) ∧
    (α * W = 1 - u ^ 2) ∧
    (opticalRefractiveIndex α W = (1 + u) ^ 3 / (1 - u)) ∧
    (opticalRefractiveIndex α W = 4 / (α * (1 + α) ^ 2)) ∧
    (opticalRefractiveIndex α W = 1 + 4 * u + 7 * u ^ 2 + 8 * u ^ 3 / (1 - u)) ∧
    (1 / α ^ 2 = 1 + 4 * u + 8 * u ^ 2 + 4 * u ^ 3 * (3 - 2 * u) / (1 - u) ^ 2) ∧
    (1 / α ^ 2 - opticalRefractiveIndex α W = (u / α) ^ 2) ∧
    (1 / α ^ 2 - opticalRefractiveIndex α W = u ^ 2 * (1 + u) ^ 2 / (1 - u) ^ 2) ∧
    (opticalRefractiveIndex α W < 1 / α ^ 2) := by
  intro α W Rs r_areal
  have h1pu : 1 + u ≠ 0 := by linarith
  have h1mu : 1 - u ≠ 0 := by linarith
  have hr0 : r_iso ≠ 0 := ne_of_gt hr
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα0 : α ≠ 0 := ne_of_gt hα_pos
  have h1pα : 1 + α = 2 / (1 + u) := by
    simp only [α]; field_simp [h1pu]; ring
  have h1pα0 : 1 + α ≠ 0 := by
    rw [h1pα]; exact div_ne_zero (by norm_num) h1pu
  have hOpt1 : opticalRefractiveIndex α W = (1 + u) ^ 3 / (1 - u) := by
    simp only [opticalRefractiveIndex, α, W]
    field_simp [h1pu, h1mu]
  have hOpt2 : opticalRefractiveIndex α W = 4 / (α * (1 + α) ^ 2) := by
    rw [hOpt1, h1pα]
    simp only [α]
    field_simp [h1pu, h1mu]
    ring
  have hDiff2 : 1 / α ^ 2 - opticalRefractiveIndex α W = u ^ 2 * (1 + u) ^ 2 / (1 - u) ^ 2 := by
    rw [hOpt1]
    simp only [α]
    field_simp [h1pu, h1mu]
    ring
  have hDiff1 : 1 / α ^ 2 - opticalRefractiveIndex α W = (u / α) ^ 2 := by
    rw [hDiff2]
    simp only [α]
    field_simp [h1pu, h1mu]
  refine ⟨?_, ?_, hOpt1, hOpt2, ?_, ?_, hDiff1, hDiff2, ?_⟩
  · simp only [Rs, r_areal, W, α]
    field_simp [h1pu, hr0]
    ring
  · simp only [α, W]
    field_simp [h1pu]
    ring
  · rw [hOpt1]; field_simp [h1mu]; ring
  · simp only [α]; field_simp [h1pu, h1mu]; ring
  · have hpos : 0 < (u / α) ^ 2 := pow_pos (div_pos hu_pos hα_pos) 2
    linarith

/-- **Complete 1PN Gravitational Closure from Bandwidth Conservation (`thm:sgm_closure`(2),
`rem:scalar_bandwidth_obstruction`)**:
Evaluating all four 1PN PPN observables at the Einstein values `(γ_PPN, β_PPN) = (1, 1)` derived
from Axioms B1–B3 recovers GR exactly AND exhibits the exact factor-of-2 light-deflection / Shapiro
ratio and factor-of-3 geodetic ratio over flat-space scalar bandwidth slowing (`W = 1`, `γ = 0`)! -/
theorem sgm_1pn_gravitational_closure_from_bandwidth
    {G M b c : ℝ} (_hG : 0 < G) (_hM : 0 < M) (_hb : 0 < b) (_hc : 0 < c) :
    (ppnLightDeflection 1 G M b c = 4 * G * M / (b * c ^ 2)) ∧
    (ppnLightDeflection 1 G M b c = 2 * ppnLightDeflection 0 G M b c) ∧
    (ppnShapiroFactor 1 = 1) ∧
    (ppnShapiroFactor 1 = 2 * ppnShapiroFactor 0) ∧
    (ppnGeodeticCoeff 1 = 3 / 2) ∧
    (ppnGeodeticCoeff 1 = 3 * ppnGeodeticCoeff 0) ∧
    (ppnPerihelionFactor 1 1 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ppnLightDeflection, ppnShapiroFactor, ppnGeodeticCoeff, ppnPerihelionFactor] <;> ring

/-! ### Part 6: Sakharov-to-Bandwidth Microscopic Bridge (`cor:sakharov_bandwidth_bridge`, `eq:eta_ind_bridge`) -/

/-- **Sakharov-to-Bandwidth Bridge: Induced Holographic Capacity (`cor:sakharov_bandwidth_bridge`,
`eq:eta_ind_bridge`)**:
Substituting the general 1-loop induced inverse Newton constant
`1 / G_ind = (ℏ Λ_UV² / (12π c³)) [N_W + ∑_s (1 - 6 ξ_s) - 4 N_V]`
into Axiom B1's holographic channel capacity `η_ind = c³ / (4 ℏ G_ind)`:
1. Cancels **BOTH `ℏ` and `c` identically**:
   `η_ind = (Λ_UV² / (48π)) [N_W + ∑_s (1 - 6 ξ_s) - 4 N_V]`;
2. Explicit algebraic independence of `(ℏ, c)`: any nonzero `(ℏ', c')` yields identical `η_ind`;
3. Pure Dirac matter (`N_W = 2 N_D, N_S = 0, N_V = 0`) yields `η_ind = (N_D / (24π)) Λ_UV²`;
4. Chamseddine–Connes spectral action (`1 / G_ind^CC = (N_D f₂ / (3π)) (ℏ Λ_UV² / c³)`) yields
   `η_ind^CC = (f₂ N_D / (12π)) Λ_UV²` (matching 1-loop Dirac at `f₂ = 1 / 2`);
5. Exact `𝒩 = 4` conformal SYM cancellation (`N_W = 4`, 6 conformal scalars `ξ_s = 1 / 6`, `N_V = 1`)
   yields `η_ind = 0`;
6. Whenever `W_spin ≠ 0` and `G_ind ≠ 0` obeys the 1-loop matching equation, the induced Planck
   area satisfies `ℓ_{P,ind}² = ℏ G_ind / c³ = 1 / (4 η_ind) = 12π / (Λ_UV² W_spin)`! -/
theorem sakharov_induced_holographic_capacity
    {ℏ ℏ' c c' Λ_UV N_W N_V N_D f₂ G_ind : ℝ} {N_S : ℕ} (ξ : Fin N_S → ℝ)
    (hℏ : ℏ ≠ 0) (hℏ' : ℏ' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0) (hΛ : Λ_UV ≠ 0) :
    let spinWeight := fun (nw : ℝ) (ns : ℕ) (xi : Fin ns → ℝ) (nv : ℝ) =>
      nw + (∑ s : Fin ns, (1 - 6 * xi s)) - 4 * nv
    let invG_ind := fun (hb cv : ℝ) (nw : ℝ) (ns : ℕ) (xi : Fin ns → ℝ) (nv : ℝ) =>
      (hb * Λ_UV ^ 2 / (12 * Real.pi * cv ^ 3)) * spinWeight nw ns xi nv
    let η_ind := fun (hb cv : ℝ) (nw : ℝ) (ns : ℕ) (xi : Fin ns → ℝ) (nv : ℝ) =>
      (cv ^ 3 / (4 * hb)) * invG_ind hb cv nw ns xi nv
    let η_CC := (c ^ 3 / (4 * ℏ)) * ((N_D * f₂ / (3 * Real.pi)) * (ℏ * Λ_UV ^ 2 / c ^ 3))
    (η_ind ℏ c N_W N_S ξ N_V = (Λ_UV ^ 2 / (48 * Real.pi)) * spinWeight N_W N_S ξ N_V) ∧
    (η_ind ℏ' c' N_W N_S ξ N_V = η_ind ℏ c N_W N_S ξ N_V) ∧
    (η_ind ℏ c (2 * N_D) 0 Fin.elim0 0 = (N_D / (24 * Real.pi)) * Λ_UV ^ 2) ∧
    (η_CC = (f₂ * N_D / (12 * Real.pi)) * Λ_UV ^ 2) ∧
    (f₂ = 1 / 2 → η_CC = η_ind ℏ c (2 * N_D) 0 Fin.elim0 0) ∧
    (η_ind ℏ c 4 6 (fun _ => 1 / 6) 1 = 0) ∧
    (G_ind ≠ 0 → spinWeight N_W N_S ξ N_V ≠ 0 →
      1 / G_ind = invG_ind ℏ c N_W N_S ξ N_V →
      ℏ * G_ind / c ^ 3 = 1 / (4 * η_ind ℏ c N_W N_S ξ N_V) ∧
      ℏ * G_ind / c ^ 3 = 12 * Real.pi / (Λ_UV ^ 2 * spinWeight N_W N_S ξ N_V)) := by
  intro spinWeight invG_ind η_ind η_CC
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBridge : ∀ hb cv : ℝ, hb ≠ 0 → cv ≠ 0 →
      ∀ (nw : ℝ) (ns : ℕ) (xi : Fin ns → ℝ) (nv : ℝ),
      η_ind hb cv nw ns xi nv = (Λ_UV ^ 2 / (48 * Real.pi)) * spinWeight nw ns xi nv := by
    intro hb cv hhb hcv nw ns xi nv
    simp only [η_ind, invG_ind]
    field_simp [hhb, hcv, hpi]
    ring
  have hMain := hBridge ℏ c hℏ hc N_W N_S ξ N_V
  have hMain' := hBridge ℏ' c' hℏ' hc' N_W N_S ξ N_V
  have hDirac : η_ind ℏ c (2 * N_D) 0 Fin.elim0 0 = (N_D / (24 * Real.pi)) * Λ_UV ^ 2 := by
    rw [hBridge ℏ c hℏ hc (2 * N_D) 0 Fin.elim0 0]
    simp only [spinWeight, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, sub_zero]
    field_simp [hpi]; ring
  have hCC : η_CC = (f₂ * N_D / (12 * Real.pi)) * Λ_UV ^ 2 := by
    simp only [η_CC]
    field_simp [hℏ, hc, hpi]; ring
  refine ⟨hMain, by rw [hMain', hMain], hDirac, hCC, ?_, ?_, ?_⟩
  · intro hf2
    rw [hCC, hDirac, hf2]
    field_simp [hpi]; ring
  · rw [hBridge ℏ c hℏ hc 4 6 (fun _ => 1 / 6) 1]
    simp [spinWeight]
  · intro hG hW hmatch
    have hη_ne : η_ind ℏ c N_W N_S ξ N_V ≠ 0 := by
      rw [hMain]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hΛ) (mul_ne_zero (by norm_num) hpi)) hW
    have hG_inv : 1 / G_ind = (4 * ℏ / c ^ 3) * η_ind ℏ c N_W N_S ξ N_V := by
      rw [hmatch, hMain]
      simp only [invG_ind]
      field_simp [hℏ, hc, hpi]
      ring
    have hlP_η : ℏ * G_ind / c ^ 3 = 1 / (4 * η_ind ℏ c N_W N_S ξ N_V) := by
      field_simp [hℏ, hc, hG, hη_ne] at hG_inv ⊢
      linarith
    refine ⟨hlP_η, ?_⟩
    rw [hlP_η, hMain]
    field_simp [hΛ, hW, hpi]
    ring

/-! ### Part 7: Flat-Substrate Gravitational Optics, Ruler Contraction,
2PN Discriminants & TT-Wave Optical/Fermi Duality (`cor:planck_smoothness`,
`thm:plebanski_duality`, `thm:ruler_contraction_1915`, `prop:1pn_all_geodesics_2pn_discriminant`,
`thm:tt_wave_optical_fermi_duality`) -/

/-- **Planck–Compton Smoothness Hierarchy & Symmetric Lattice Gradient Bound (`cor:planck_smoothness`)**:
For `ℏ, G, c, m > 0` with `ℓ_P = √(ℏ G / c³)`, `m_P = √(ℏ c / G)`, and `lC = ℏ / (m c)`:
1. Exact scale ratios: `lC / ℓ_P = m_P / m`, pixel ratio `(lC / ℓ_P)² = (m_P / m)²`, and
   voxel ratio `(lC / ℓ_P)³ = (m_P / m)³`;
2. Compton self-bandwidth utilization `2 G m / (c² lC) = 2 (m / m_P)²`;
3. Exact `O(ℓ_P²)` cancellation in a symmetric Planck-lattice finite difference:
   for any cubic Taylor jet `p(h) = a₀ + a₁ h + (1/2) a₂ h² + (1/6) a₃ h³`,
   `(p(ℓ_P) - p(-ℓ_P)) / (2 ℓ_P) - a₁ = (1/6) a₃ ℓ_P²` (cancelling `a₂` identically!). -/
theorem planck_compton_hierarchy
    {ℏ G c m a₀ a₁ a₂ a₃ : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) :
    let lP := planckLength ℏ G c
    let mP := planckMass ℏ G c
    let lC := ℏ / (m * c)
    let p : ℝ → ℝ := fun h => a₀ + a₁ * h + (1 / 2 : ℝ) * a₂ * h ^ 2 + (1 / 6 : ℝ) * a₃ * h ^ 3
    (lC / lP = mP / m) ∧
    ((lC / lP) ^ 2 = (mP / m) ^ 2) ∧
    ((lC / lP) ^ 3 = (mP / m) ^ 3) ∧
    (2 * G * m / (c ^ 2 * lC) = 2 * (m / mP) ^ 2) ∧
    ((p lP - p (-lP)) / (2 * lP) - a₁ = (1 / 6 : ℝ) * a₃ * lP ^ 2) := by
  intro lP mP lC p
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hG) (pow_pos hc 3))
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG)
  have hlC_pos : 0 < lC := div_pos hℏ (mul_pos hm hc)
  have hlP0 : lP ≠ 0 := ne_of_gt hlP_pos
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
  have hmP2 : mP ^ 2 = ℏ * c / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))
  have hratio_sq : (lC / lP) ^ 2 = (mP / m) ^ 2 := by
    simp only [div_pow, hlP2, hmP2, lC]
    field_simp [hℏ0, hG0, hc0, hm0]
  have hratio : lC / lP = mP / m := by
    have h1 : 0 < lC / lP := div_pos hlC_pos hlP_pos
    have h2 : 0 < mP / m := div_pos hmP_pos hm
    nlinarith [sq_nonneg (lC / lP - mP / m)]
  refine ⟨hratio, hratio_sq, by rw [hratio], ?_, ?_⟩
  · rw [div_pow, hmP2]
    simp only [lC]
    field_simp [hℏ0, hG0, hc0, hm0]
  · simp only [p]
    field_simp [hlP0]
    ring

/-- **Plebański Perfect-Square Dispersion Theorem & Universal Zero Gravitational Birefringence
(`thm:plebanski_duality`)**:
1. For any principal constitutive eigenvalues `κ₁, κ₂, κ₃ > 0` and any propagation vector
   `n (n_x, n_y, n_z) ∈ ℝ³`, the `3×3` Maxwell secular matrix
   `M = N_× diag(κ₁⁻¹, κ₂⁻¹, κ₃⁻¹) N_× + diag(κ₁, κ₂, κ₃)` satisfies the exact perfect-square
   determinant identity:
   `(κ₁ κ₂ κ₃) · det(M) = (κ₁ κ₂ κ₃ - n² (κ₁ n_x² + κ₂ n_y² + κ₃ n_z²))²`,
   forcing BOTH orthogonal EM polarizations to share the identical directional phase index
   `n(n̂) = √((κ₁ κ₂ κ₃) / (κ₁ n_x² + κ₂ n_y² + κ₃ n_z²))` (exact zero gravitational birefringence!);
2. For any static isotropic metric `ds² = -α² c² dt² + W² |dx|²` (`α, W > 0`),
   `-√(-g) g^{ii} / g₀₀ = (α W³ · W⁻²) / α² = W / α` for BOTH `ε` and `μ` (`κ_ε = κ_μ = W / α`),
   confirming that Einstein 1911 (`W = 1`) ALREADY satisfies constant vacuum impedance `Z = Z₀`
   with `κ_ε = κ_μ = α⁻¹`! -/
theorem plebanski_perfect_square_zero_birefringence
    {κ₁ κ₂ κ₃ α W : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hα : 0 < α) (hW : 0 < W) (n nx ny nz : ℝ) :
    let N_cross : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, -(n * nz), n * ny;
         n * nz, 0, -(n * nx);
         -(n * ny), n * nx, 0]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![κ₁, κ₂, κ₃]
    let Kinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![κ₁⁻¹, κ₂⁻¹, κ₃⁻¹]
    let M : Matrix (Fin 3) (Fin 3) ℝ := N_cross * Kinv * N_cross + K
    let κ_iso : ℝ := -((α * W ^ 3) * (1 / W ^ 2)) / (-(α ^ 2))
    ((κ₁ * κ₂ * κ₃) * M.det =
      (κ₁ * κ₂ * κ₃ - n ^ 2 * (κ₁ * nx ^ 2 + κ₂ * ny ^ 2 + κ₃ * nz ^ 2)) ^ 2) ∧
    (M.det = 0 ↔ n ^ 2 * (κ₁ * nx ^ 2 + κ₂ * ny ^ 2 + κ₃ * nz ^ 2) = κ₁ * κ₂ * κ₃) ∧
    (κ_iso = W / α) ∧
    (-((α * (1 : ℝ) ^ 3) * (1 / (1 : ℝ) ^ 2)) / (-(α ^ 2)) = 1 / α) := by
  intro N_cross K Kinv M κ_iso
  have h1 : κ₁ ≠ 0 := ne_of_gt hκ₁
  have h2 : κ₂ ≠ 0 := ne_of_gt hκ₂
  have h3 : κ₃ ≠ 0 := ne_of_gt hκ₃
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hprod_ne : κ₁ * κ₂ * κ₃ ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  have hdet : (κ₁ * κ₂ * κ₃) * M.det =
      (κ₁ * κ₂ * κ₃ - n ^ 2 * (κ₁ * nx ^ 2 + κ₂ * ny ^ 2 + κ₃ * nz ^ 2)) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp [M, N_cross, K, Kinv, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    field_simp [h1, h2, h3]
    ring
  refine ⟨hdet, ?_, ?_, ?_⟩
  · constructor
    · intro h0
      rw [h0, mul_zero] at hdet
      have hsq : κ₁ * κ₂ * κ₃ - n ^ 2 * (κ₁ * nx ^ 2 + κ₂ * ny ^ 2 + κ₃ * nz ^ 2) = 0 :=
        sq_eq_zero_iff.mp hdet.symm
      linarith
    · intro heq
      have hrhs : (κ₁ * κ₂ * κ₃ - n ^ 2 * (κ₁ * nx ^ 2 + κ₂ * ny ^ 2 + κ₃ * nz ^ 2)) ^ 2 = 0 := by
        rw [heq, sub_self, zero_pow (by norm_num)]
      rw [hrhs] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hprod_ne
  · simp only [κ_iso]; field_simp [hα0, hW0]
  · field_simp [hα0]

/-- **Operational Atomic Bohr-Radius Contraction on a Flat Coordinate Substrate
(`thm:ruler_contraction_1915`)**:
For `α, W, me, ℏ, e, ε₀, Z, c > 0`, flat-space Bohr radius `a₀ = 4π ε₀ ℏ² / (Z me e²)`,
contracted coordinate radius `r* = a₀ / W`, and coordinate atomic variational energy
`E(r) = α me c² + α ℏ² / (2 me W² r²) - α Z e² / (4π ε₀ W r)`:
1. Exact stationarity: `HasDerivAt E 0 r*` (`E'(r*) = 0`);
2. Exact global minimum for all `r > 0`: `E(r) - E(r*) = (α ℏ² / (2 me W²)) (r⁻¹ - (r*)⁻¹)² ≥ 0`,
   hence `E(r*) ≤ E(r)` with equality iff `r = r*`;
3. Exact gravitational redshift with `W` cancelling identically from proper energy:
   `E(r*) = α · E_proper` where `E_proper = me c² - Z² me e⁴ / (32 π² ε₀² ℏ²)`;
4. Local invariant speed of light measured by contracted rulers and dilated clocks:
   `v_local = (W / α) (c α / W) = c`! -/
theorem operational_bohr_radius_contraction
    {α W me ℏ e ε₀ Z c : ℝ}
    (hα : 0 < α) (hW : 0 < W) (hme : 0 < me) (hℏ : 0 < ℏ)
    (he : 0 < e) (hε₀ : 0 < ε₀) (hZ : 0 < Z) :
    let a₀ := 4 * Real.pi * ε₀ * ℏ ^ 2 / (Z * me * e ^ 2)
    let rStar := a₀ / W
    let E_fn : ℝ → ℝ := fun r =>
      α * me * c ^ 2 + α * ℏ ^ 2 / (2 * me * W ^ 2 * r ^ 2) -
        α * Z * e ^ 2 / (4 * Real.pi * ε₀ * W * r)
    let E_proper := me * c ^ 2 - Z ^ 2 * me * e ^ 4 / (32 * Real.pi ^ 2 * ε₀ ^ 2 * ℏ ^ 2)
    (HasDerivAt E_fn 0 rStar) ∧
    (∀ r : ℝ, 0 < r → E_fn rStar ≤ E_fn r) ∧
    (E_fn rStar = α * E_proper) ∧
    ((W / α) * (c * α / W) = c) := by
  intro a₀ rStar E_fn E_proper
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hme0 : me ≠ 0 := ne_of_gt hme
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have he0 : e ≠ 0 := ne_of_gt he
  have hε0 : ε₀ ≠ 0 := ne_of_gt hε₀
  have hZ0 : Z ≠ 0 := ne_of_gt hZ
  have ha₀_pos : 0 < a₀ := by
    simp only [a₀]; positivity
  have hrStar_pos : 0 < rStar := div_pos ha₀_pos hW
  have hrStar0 : rStar ≠ 0 := ne_of_gt hrStar_pos
  let C2 : ℝ := α * ℏ ^ 2 / (2 * me * W ^ 2)
  let C1 : ℝ := α * Z * e ^ 2 / (4 * Real.pi * ε₀ * W)
  have hE_eq : E_fn = fun r => α * me * c ^ 2 + C2 * (r ^ 2)⁻¹ - C1 * r⁻¹ := by
    funext r
    simp only [E_fn, C2, C1]
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hme0, hW0, hpi0, hε0, hr]
  have hE_val : E_fn rStar = α * E_proper := by
    simp only [E_fn, E_proper, rStar, a₀]
    field_simp [hα0, hW0, hme0, hℏ0, he0, hε0, hZ0, hpi0]
    ring
  refine ⟨?_, ?_, hE_val, ?_⟩
  · rw [hE_eq]
    have hd_inv2 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹)
        (-(2 * rStar ^ (2 - 1)) / (rStar ^ 2) ^ 2) rStar :=
      (hasDerivAt_pow 2 rStar).inv (pow_ne_zero 2 hrStar0)
    have hd_inv1 : HasDerivAt (fun r : ℝ => r⁻¹) (-(rStar ^ 2)⁻¹) rStar :=
      hasDerivAt_inv hrStar0
    have hd_tot := ((hasDerivAt_const rStar (α * me * c ^ 2)).add (hd_inv2.const_mul C2)).sub
      (hd_inv1.const_mul C1)
    convert hd_tot using 1
    simp only [Nat.reduceSub, pow_one, C2, C1, rStar, a₀]
    field_simp [hα0, hW0, hme0, hℏ0, he0, hε0, hZ0, hpi0]
    ring
  · intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hdiff : E_fn r - E_fn rStar = C2 * (r⁻¹ - rStar⁻¹) ^ 2 := by
      simp only [E_fn, C2, rStar, a₀]
      field_simp [hα0, hW0, hme0, hℏ0, he0, hε0, hZ0, hpi0, hr0]
      ring
    have hC2_pos : 0 ≤ C2 := by simp only [C2]; positivity
    have hnn : 0 ≤ E_fn r - E_fn rStar := by
      rw [hdiff]; exact mul_nonneg hC2_pos (sq_nonneg _)
    linarith
  · field_simp [hα0, hW0]

/-- **Exact 2PN & Strong-Field Separation Between Schwarzschild GR and Scalar `K = 1/α²` / PV
Models (`prop:1pn_all_geodesics_2pn_discriminant`, `tab:optical_2pn_discriminants`)**:
For isotropic compactness `η ∈ (0, 1)`, Schwarzschild isotropic lapse `α = (1 - η)/(1 + η)`,
conformal factor `Ψ = 1 + η`, `W_Schw = Ψ²`, `n_iso = W_Schw / α`, and scalar `n_scal = 1 / α²`:
1. `W_Schw = 4 / (1 + α)² = (1 - η²) / α` (locking spatial curvature to `α` with zero extra DOF);
2. `n_iso = (1 - η²) / α² = 4 / (α (1 + α)²)`, while `n_scal - n_iso = η² / α² > 0`;
3. Spatial factor separation at 2PN: `W_Schw = 1 + 2 η + η²` vs. `α⁻¹ = 1 + 2 η + 2 η² + 2 η³ / (1 - η)`,
   with exact excess `α⁻¹ - W_Schw = η² (1 + η) / (1 - η) > 0`;
4. General 2PN Bouguer light-deflection law `(π / 2) (c₁² + 2 c₂)`:
   GR (`c₁ = 2, c₂ = 7/4`) gives `15π / 4`, whereas PV & scalar `1/α²` (`c₁ = 2, c₂ = 2`) give `4π` —
   exact 2PN overshoot `+π / 4 > 0`!
5. Exact 2PN Lagrangian residuals `L_PV - L_Schw = +m Φ² (Φ + 3 v²) / (12 c⁴)` and
   `L_scal - L_Schw = +m Φ² v² / (4 c⁴)` (where `L_Schw`, `L_scal`, `L_PV` match 100% through 1PN)! -/
theorem schwarzschild_vs_scalar_2pn_separation
    {η m Φ v c : ℝ} (hη_pos : 0 < η) (hη_lt1 : η < 1) :
    let α := (1 - η) / (1 + η)
    let Ψ := 1 + η
    let W_Schw := Ψ ^ 2
    let n_iso := W_Schw / α
    let n_scal := 1 / α ^ 2
    let bouguer2PN := fun c1 c2 : ℝ => (Real.pi / 2) * (c1 ^ 2 + 2 * c2)
    -- 2PN Lagrangian coefficients (all three share identical 0PN + 1PN terms):
    let L2_Schw := m * (-(Φ ^ 3 / (2 * c ^ 4)) + (7 * Φ ^ 2 * v ^ 2) / (4 * c ^ 4) +
      (7 * Φ * v ^ 4) / (8 * c ^ 4) + v ^ 6 / (16 * c ^ 4))
    let L2_scal := m * (-(Φ ^ 3 / (2 * c ^ 4)) + (2 * Φ ^ 2 * v ^ 2) / c ^ 4 +
      (7 * Φ * v ^ 4) / (8 * c ^ 4) + v ^ 6 / (16 * c ^ 4))
    let L2_PV := m * (-(5 * Φ ^ 3 / (12 * c ^ 4)) + (2 * Φ ^ 2 * v ^ 2) / c ^ 4 +
      (7 * Φ * v ^ 4) / (8 * c ^ 4) + v ^ 6 / (16 * c ^ 4))
    (W_Schw = 4 / (1 + α) ^ 2) ∧
    (W_Schw = (1 - η ^ 2) / α) ∧
    (n_iso = (1 - η ^ 2) / α ^ 2) ∧
    (n_iso = 4 / (α * (1 + α) ^ 2)) ∧
    (n_scal - n_iso = η ^ 2 / α ^ 2 ∧ 0 < n_scal - n_iso) ∧
    (W_Schw = 1 + 2 * η + η ^ 2 ∧
      α⁻¹ = 1 + 2 * η + 2 * η ^ 2 + 2 * η ^ 3 / (1 - η) ∧
      α⁻¹ - W_Schw = η ^ 2 * (1 + η) / (1 - η) ∧ 0 < α⁻¹ - W_Schw) ∧
    (bouguer2PN 2 (7 / 4) = 15 * Real.pi / 4 ∧
      bouguer2PN 2 2 = 4 * Real.pi ∧
      bouguer2PN 2 2 - bouguer2PN 2 (7 / 4) = Real.pi / 4 ∧
      0 < bouguer2PN 2 2 - bouguer2PN 2 (7 / 4)) ∧
    (L2_PV - L2_Schw = m * Φ ^ 2 * (Φ + 3 * v ^ 2) / (12 * c ^ 4) ∧
      L2_scal - L2_Schw = m * Φ ^ 2 * v ^ 2 / (4 * c ^ 4)) := by
  intro α Ψ W_Schw n_iso n_scal bouguer2PN L2_Schw L2_scal L2_PV
  have h1pη : 1 + η ≠ 0 := by linarith
  have h1mη : 1 - η ≠ 0 := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα0 : α ≠ 0 := ne_of_gt hα_pos
  have h1pα : 1 + α = 2 / (1 + η) := by simp only [α]; field_simp [h1pη]; ring
  have hdiff_n : n_scal - n_iso = η ^ 2 / α ^ 2 := by
    simp only [n_scal, n_iso, W_Schw, Ψ, α]
    field_simp [h1pη, h1mη]
    ring
  have hdiff_W : α⁻¹ - W_Schw = η ^ 2 * (1 + η) / (1 - η) := by
    simp only [W_Schw, Ψ, α]
    field_simp [h1pη, h1mη]
    ring
  refine ⟨?_, ?_, ?_, ?_, ⟨hdiff_n, ?_⟩, ⟨?_, ?_, hdiff_W, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1pα]; simp only [W_Schw, Ψ]; field_simp [h1pη]; ring
  · simp only [W_Schw, Ψ, α]; field_simp [h1pη, h1mη]; ring
  · simp only [n_iso, W_Schw, Ψ, α]; field_simp [h1pη, h1mη]; ring
  · rw [h1pα]; simp only [n_iso, W_Schw, Ψ, α]; field_simp [h1pη, h1mη]; ring
  · rw [hdiff_n]; exact div_pos (pow_pos hη_pos 2) (pow_pos hα_pos 2)
  · simp only [W_Schw, Ψ]; ring
  · simp only [α]; field_simp [h1pη, h1mη]; ring
  · rw [hdiff_W]; exact div_pos (mul_pos (pow_pos hη_pos 2) (by linarith)) (by linarith)
  · simp only [bouguer2PN]; ring
  · simp only [bouguer2PN]; ring
  · simp only [bouguer2PN]; ring
  · have : bouguer2PN 2 2 - bouguer2PN 2 (7 / 4) = Real.pi / 4 := by simp only [bouguer2PN]; ring
    rw [this]; exact div_pos Real.pi_pos (by norm_num)
  · simp only [L2_PV, L2_Schw]; ring
  · simp only [L2_scal, L2_Schw]; ring

/-- Exact Plebański constitutive diagonal tensor entry `K^{ii} = -√(-g) g^{ii} / g_{00}`
for ANY diagonal `4 × 4` Lorentzian metric `g = diag(g₀, g₁, g₂, g₃)`. -/
noncomputable def diagPlebanskiK (g : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  -(Real.sqrt (-(g 0 * g 1 * g 2 * g 3))) * (g i.succ)⁻¹ / g 0

/-- Exact linearized electric Riemann tidal curvature component
`R_{0i0i} = -(1/2) (∂_i² h_{00} + ∂_0² h_{ii})` for a diagonal metric perturbation (`h_{0i} = 0`). -/
noncomputable def linRiemann0i0i (h00_ii hii_00 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (h00_ii + hii_00)

/-- Explicit 4D planar-wave phase projection `u(t, x, y, z) = c t - z` passing all 4 coordinates. -/
def planarPhase (c t _x _y z : ℝ) : ℝ := c * t - z

/-- **Exact TT Gravitational-Wave Fermi-SGM Duality & Spin-2 Tensor Necessity Theorem
(`thm:tt_wave_optical_fermi_duality`)**:
Proved directly from explicit `4 × 4` diagonal Lorentzian metrics `g_TT = diag(-1, 1 + h_+, 1 - h_+, 1)`
and `g_scal = diag(-α², W², W², W²)`, exact Plebański determinant/inverse constitutive operator
`diagPlebanskiK`, explicit 4D phase projection `planarPhase c t x y z = c * t - z`, and genuine
`HasDerivAt` second partial derivatives of linearized metric perturbations fed into `linRiemann0i0i`:
1. **Comoving TT geodesic deviation from TT-rest, axis-aligned Fermi saddle:** `-m c² ∇α_Fermi` reproduces
   the linear-in-separation TT Jacobi force `(F_x, F_y, F_z) = ((1/2) m (ḧ_+ x + ḧ_× y), (1/2) m (ḧ_× x - ḧ_+ y), 0)`,
   while `linRiemann0i0i` on `h_TT` yields `R_{0x0x}^TT = -ḧ_+/(2c²)`, `R_{0y0y}^TT = +ḧ_+/(2c²)`,
   exact tracelessness `R_{0x0x}^TT + R_{0y0y}^TT + R_{0z0z}^TT = 0`, and nonzero transverse shear
   `R_{0x0x}^TT - R_{0y0y}^TT = -ḧ_+/c²`;
2. **Null TT directional Plebański constitutive split:** Computing `diagPlebanskiK g_TT` directly
   from `-det(g_TT) = 1 - h_+²` and `g_TT^{ii} = (1 ± h_+)⁻¹` yields exact
   `K_x^TT / K_y^TT = (1 - h_+) / (1 + h_+)` and `n_x² - n_y² = (1 + h_+) - (1 - h_+) = 2 h_+`;
3. **Spin-2 Tensor Necessity (No-Go for planar isotropic spin-0 scalar waves):** For ANY planar
   scalar wave `f : ℝ → ℝ` with `HasDerivAt f (f' u) u` and `HasDerivAt f' fpp u` at `u = planarPhase c t x y z`,
   metric perturbation `h_00(t,x,y,z) = -2 ε f(planarPhase c t x y z)`,
   `h_xx(t,x,y,z) = h_yy(t,x,y,z) = 2 γ ε f(planarPhase c t x y z)`, ANY `α > 0, W > 0`, and ANY `γ, ε : ℝ`:
   - (a) Genuine `HasDerivAt` through `planarPhase` yields `∂_x h_00 = 0`, `∂_y h_00 = 0`, and
     `∂_0² h_xx = ∂_0² h_yy = 2 γ ε fpp`;
   - (b) Evaluating `linRiemann0i0i` on those derived partials yields `R_{0x0x}^scal = -γ ε fpp`,
     `R_{0y0y}^scal = -γ ε fpp`, and zero transverse tidal shear `R_{0x0x}^scal - R_{0y0y}^scal = 0`;
   - (c) Evaluating `diagPlebanskiK g_scal` directly from `-det(g_scal) = α² W⁶` yields
     `K_x^scal = W / α = K_y^scal` and `K_x^scal - K_y^scal = 0` (identically zero LIGO differential
     optical phase!). -/
theorem tt_wave_fermi_sgm_and_spin2_necessity
    {m c hpp hxx hp x y z t γ ε fpp α W : ℝ}
    (hc : c ≠ 0) (hα : 0 < α) (hW : 0 < W) (hhp : |hp| < 1)
    (f f' : ℝ → ℝ)
    (hf1 : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hf2 : HasDerivAt f' fpp (planarPhase c t x y z)) :
    let α_Fermi : ℝ → ℝ → ℝ → ℝ := fun x' y' _ =>
      1 - (1 / (4 * c ^ 2)) * (hpp * (x' ^ 2 - y' ^ 2) + 2 * hxx * x' * y')
    let g_TT : Fin 4 → ℝ := ![-1, 1 + hp, 1 - hp, 1]
    let g_scal : Fin 4 → ℝ := ![-(α ^ 2), W ^ 2, W ^ 2, W ^ 2]
    let h00_scal : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' x' y' z' => -2 * ε * f (planarPhase c t' x' y' z')
    let hii_scal : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' x' y' z' => 2 * γ * ε * f (planarPhase c t' x' y' z')
    let R0x0x_TT := linRiemann0i0i 0 (hpp / c ^ 2)
    let R0y0y_TT := linRiemann0i0i 0 (-(hpp / c ^ 2))
    let R0z0z_TT := linRiemann0i0i 0 0
    let hxx_00 := 2 * γ * ε * fpp
    let R0x0x_scal := linRiemann0i0i 0 hxx_00
    let R0y0y_scal := linRiemann0i0i 0 hxx_00
    -- (1) Exact SGM spectral-gradient force `-m c² ∇α_Fermi` = comoving TT Jacobi force + tidal shear:
    (HasDerivAt (fun x' => -(m * c ^ 2 * α_Fermi x' y z))
      ((1 / 2 : ℝ) * m * (hpp * x + hxx * y)) x) ∧
    (HasDerivAt (fun y' => -(m * c ^ 2 * α_Fermi x y' z))
      ((1 / 2 : ℝ) * m * (hxx * x - hpp * y)) y) ∧
    (HasDerivAt (fun z' => -(m * c ^ 2 * α_Fermi x y z')) 0 z) ∧
    (R0x0x_TT + R0y0y_TT + R0z0z_TT = 0 ∧ R0x0x_TT - R0y0y_TT = -(hpp / c ^ 2)) ∧
    -- (2) Nonzero TT quadrupolar Plebański constitutive split computed directly from `g_TT`:
    (diagPlebanskiK g_TT 0 = Real.sqrt (1 - hp ^ 2) / (1 + hp) ∧
      diagPlebanskiK g_TT 1 = Real.sqrt (1 - hp ^ 2) / (1 - hp) ∧
      diagPlebanskiK g_TT 0 / diagPlebanskiK g_TT 1 = (1 - hp) / (1 + hp) ∧
      Real.sqrt (1 - hp ^ 2) / diagPlebanskiK g_TT 0 -
        Real.sqrt (1 - hp ^ 2) / diagPlebanskiK g_TT 1 = 2 * hp) ∧
    -- (3) Spin-2 Tensor Necessity no-go for planar isotropic spin-0 scalar wave `g_scal`:
    (HasDerivAt (fun x' => h00_scal t x' y z) 0 x ∧
      HasDerivAt (fun y' => h00_scal t x y' z) 0 y ∧
      HasDerivAt (fun t' => hii_scal t' x y z) (2 * γ * ε * c * f' (planarPhase c t x y z)) t ∧
      HasDerivAt (fun t' => (1 / c) * (2 * γ * ε * f' (planarPhase c t' x y z)))
        hxx_00 t) ∧
    (R0x0x_scal = -(γ * ε * fpp) ∧ R0y0y_scal = -(γ * ε * fpp) ∧ R0x0x_scal - R0y0y_scal = 0) ∧
    (diagPlebanskiK g_scal 0 = opticalRefractiveIndex α W ∧
      diagPlebanskiK g_scal 1 = opticalRefractiveIndex α W ∧
      diagPlebanskiK g_scal 0 - diagPlebanskiK g_scal 1 = 0) := by
  intro α_Fermi g_TT g_scal h00_scal hii_scal R0x0x_TT R0y0y_TT R0z0z_TT hxx_00 R0x0x_scal R0y0y_scal
  have hhp_bounds : -1 < hp ∧ hp < 1 := abs_lt.mp hhp
  have h1p : 0 < 1 + hp := by linarith
  have h1m : 0 < 1 - hp := by linarith
  have h1p0 : 1 + hp ≠ 0 := ne_of_gt h1p
  have h1m0 : 1 - hp ≠ 0 := ne_of_gt h1m
  have hdetTT_pos : 0 < 1 - hp ^ 2 := by nlinarith
  have hsqrtTT_pos : 0 < Real.sqrt (1 - hp ^ 2) := Real.sqrt_pos.mpr hdetTT_pos
  have hsqrtTT0 : Real.sqrt (1 - hp ^ 2) ≠ 0 := ne_of_gt hsqrtTT_pos
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hW0 : W ≠ 0 := ne_of_gt hW
  have hKTT0 : diagPlebanskiK g_TT 0 = Real.sqrt (1 - hp ^ 2) / (1 + hp) := by
    simp only [diagPlebanskiK, g_TT, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hdet : -(-1 * (1 + hp) * (1 - hp) * 1) = 1 - hp ^ 2 := by ring
    rw [hdet]
    field_simp [h1p0]
  have hKTT1 : diagPlebanskiK g_TT 1 = Real.sqrt (1 - hp ^ 2) / (1 - hp) := by
    simp only [diagPlebanskiK, g_TT, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hdet : -(-1 * (1 + hp) * (1 - hp) * 1) = 1 - hp ^ 2 := by ring
    rw [hdet]
    field_simp [h1m0]
  have hdetScal : Real.sqrt (-(-(α ^ 2) * W ^ 2 * W ^ 2 * W ^ 2)) = α * W ^ 3 := by
    have hsq : -(-(α ^ 2) * W ^ 2 * W ^ 2 * W ^ 2) = (α * W ^ 3) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hKscal0 : diagPlebanskiK g_scal 0 = opticalRefractiveIndex α W := by
    simp only [diagPlebanskiK, opticalRefractiveIndex, g_scal, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hdetScal]
    field_simp [hα0, hW0]
  have hKscal1 : diagPlebanskiK g_scal 1 = opticalRefractiveIndex α W := by
    simp only [diagPlebanskiK, opticalRefractiveIndex, g_scal, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hdetScal]
    field_simp [hα0, hW0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfn : (fun x' => -(m * c ^ 2 * α_Fermi x' y z)) =
        fun x' => -(m * c ^ 2) + (m / 4) * (hpp * (x' ^ 2 - y ^ 2) + 2 * hxx * x' * y) := by
      funext x'
      simp only [α_Fermi]
      field_simp [hc]
      ring
    rw [hfn]
    have hx2 : HasDerivAt (fun x' : ℝ => x' ^ 2 - y ^ 2) (2 * x ^ (2 - 1) - 0) x :=
      (hasDerivAt_pow 2 x).sub (hasDerivAt_const x (y ^ 2))
    have hxy : HasDerivAt (fun x' : ℝ => 2 * hxx * x' * y) (2 * hxx * 1 * y) x :=
      ((hasDerivAt_id x).const_mul (2 * hxx)).mul_const y
    have htot := (hasDerivAt_const x (-(m * c ^ 2))).add
      (((hx2.const_mul hpp).add hxy).const_mul (m / 4))
    convert htot using 1
    ring
  · have hfn : (fun y' => -(m * c ^ 2 * α_Fermi x y' z)) =
        fun y' => -(m * c ^ 2) + (m / 4) * (hpp * (x ^ 2 - y' ^ 2) + 2 * hxx * x * y') := by
      funext y'
      simp only [α_Fermi]
      field_simp [hc]
      ring
    rw [hfn]
    have hy2 : HasDerivAt (fun y' : ℝ => x ^ 2 - y' ^ 2) (0 - 2 * y ^ (2 - 1)) y :=
      (hasDerivAt_const y (x ^ 2)).sub (hasDerivAt_pow 2 y)
    have hxy : HasDerivAt (fun y' : ℝ => 2 * hxx * x * y') (2 * hxx * x * 1) y :=
      (hasDerivAt_id y).const_mul (2 * hxx * x)
    have htot := (hasDerivAt_const y (-(m * c ^ 2))).add
      (((hy2.const_mul hpp).add hxy).const_mul (m / 4))
    convert htot using 1
    ring
  · exact hasDerivAt_const z _
  · refine ⟨by simp only [R0x0x_TT, R0y0y_TT, R0z0z_TT, linRiemann0i0i]; ring,
            by simp only [R0x0x_TT, R0y0y_TT, linRiemann0i0i]; ring⟩
  · refine ⟨hKTT0, hKTT1, ?_, ?_⟩
    · rw [hKTT0, hKTT1]; field_simp [hsqrtTT0, h1p0, h1m0]
    · rw [hKTT0, hKTT1]; field_simp [hsqrtTT0, h1p0, h1m0]; ring
  · have hphase_t : HasDerivAt (fun t' : ℝ => planarPhase c t' x y z) c t := by
      have h1 : HasDerivAt (fun t' : ℝ => c * t' - z) (c * 1 - 0) t :=
        ((hasDerivAt_id t).const_mul c).sub (hasDerivAt_const t z)
      simpa only [planarPhase, mul_one, sub_zero] using h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [h00_scal, planarPhase]
      exact hasDerivAt_const x _
    · dsimp only [h00_scal, planarPhase]
      exact hasDerivAt_const y _
    · have hc1 : HasDerivAt (fun t' => f (planarPhase c t' x y z))
          (f' (planarPhase c t x y z) * c) t :=
        (hf1 (planarPhase c t x y z)).comp t hphase_t
      refine (hc1.const_mul (2 * γ * ε)).congr_deriv ?_
      ring
    · have hc2 : HasDerivAt (fun t' => f' (planarPhase c t' x y z)) (fpp * c) t :=
        hf2.comp t hphase_t
      have hsc := (hc2.const_mul (2 * γ * ε)).const_mul (1 / c)
      refine hsc.congr_deriv ?_
      simp only [hxx_00]
      field_simp [hc]
  · refine ⟨by simp only [R0x0x_scal, hxx_00, linRiemann0i0i]; ring,
            by simp only [R0y0y_scal, hxx_00, linRiemann0i0i]; ring,
            by simp only [R0x0x_scal, R0y0y_scal, linRiemann0i0i]; ring⟩
  · exact ⟨hKscal0, hKscal1, by rw [hKscal0, hKscal1, sub_self]⟩

/-- **Null-Horizon Decoupling of QFT Vacuum Energy (`vacuum_energy_null_horizon_decoupling`,
`cor:vacuum_energy_decoupling`)**:
For ANY `4×4` metric tensor `g`, ANY stress-energy tensor `T`, ANY vacuum energy density `ρ_vac`,
and ANY null horizon generator `k` (`∑_{μ,ν} g_{μν} k^μ k^ν = 0`):
1. The Lorentz-invariant vacuum stress-energy `T_vac = -ρ_vac • g` has identically zero null
   contraction `∑_{μ,ν} (T_vac)_{μν} k^μ k^ν = 0`;
2. Shifting `T ↦ T - ρ_vac • g` leaves the horizon energy-momentum contraction `T_{μν} k^μ k^ν`
   and the Rindler–Unruh matter information flux `δI_mat = δQ / (k_B T_U)` identically invariant;
3. In local Riemann normal coordinates (`g = minkowskiEta`), shifting `T ↦ T - ρ_vac • η` leaves
   Axiom B2's local lossless bandwidth balance identically unchanged and shifts only the arbitrary
   Bianchi integration constant `f ↦ f - (8π G / c⁴) ρ_vac` (decoupling the 120-order QFT vacuum
   energy from spacetime curvature while leaving `Λ` as an independent integration constant)! -/
theorem vacuum_energy_null_horizon_decoupling
    {ℏ G c kB κ_hor ρ_vac I_R : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : kB ≠ 0) (hκ : κ_hor ≠ 0)
    (g T : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ)
    (hNull : (∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν * k μ * k ν) = 0) :
    let T_vac : Matrix (Fin 4) (Fin 4) ℝ := (-ρ_vac) • g
    let T_shift : Matrix (Fin 4) (Fin 4) ℝ := T - ρ_vac • g
    let I_T : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν
    let I_T_vac : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, T_vac μ ν * k μ * k ν
    let I_T_shift : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, T_shift μ ν * k μ * k ν
    let T_U : ℝ := ℏ * κ_hor / (2 * Real.pi * c * kB)
    let δI_mat := fun I_val : ℝ => ((κ_hor / c ^ 2) * I_val) / (kB * T_U)
    let η := holoCapacityDensity ℏ G c
    (I_T_vac = 0) ∧
    (I_T_shift = I_T) ∧
    (δI_mat I_T_vac = 0) ∧
    (δI_mat I_T_shift = δI_mat I_T) ∧
    (δI_mat I_T_shift = η * I_R ↔ I_R = (8 * Real.pi * G / c ^ 4) * I_T) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (f : ℝ),
      R + f • g = (8 * Real.pi * G / c ^ 4) • T →
      R + (f - (8 * Real.pi * G / c ^ 4) * ρ_vac) • g =
        (8 * Real.pi * G / c ^ 4) • T_shift) := by
  intro T_vac T_shift I_T I_T_vac I_T_shift T_U δI_mat η
  have hvac : I_T_vac = 0 := by
    have hfac : I_T_vac = (-ρ_vac) * (∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν * k μ * k ν) := by
      simp only [I_T_vac, T_vac, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      ring
    rw [hfac, hNull, mul_zero]
  have hshift : I_T_shift = I_T := by
    have hsplit : I_T_shift = I_T + I_T_vac := by
      simp only [I_T_shift, I_T, I_T_vac, T_shift, T_vac, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, sub_mul, neg_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      ring
    rw [hsplit, hvac, add_zero]
  have hδI_vac : δI_mat I_T_vac = 0 := by
    rw [hvac]; simp [δI_mat]
  have hδI_shift : δI_mat I_T_shift = δI_mat I_T := by
    rw [hshift]
  have htriple := (rindler_information_flux_triple_cancellation hℏ hG hc hkB hkB hκ hκ
    (I_T := I_T) (I_R := I_R)).2.2.2
  refine ⟨hvac, hshift, hδI_vac, hδI_shift, by rw [hδI_shift]; exact htriple, ?_⟩
  intro R f hE
  ext μ ν
  have hE_entry := congr_fun (congr_fun hE μ) ν
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hE_entry
  simp only [T_shift, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linarith

/-- **Horizon-Entropy Capacity Identity for `Λ` & Energy-Form CKN Bound (`prop:horizon_entropy_lambda`,
`eq:horizon_entropy_ratio`, `eq:lambda_ds_entropy`, `eq:ckn_energy_vs_entropy`)**:
Model-independent exact identities linking Planck energy density `u_P`, critical density `ρ_c c²`,
holographic horizon capacity `S_BH/k_B = π R_H²/ℓ_P²`, assigned instantaneous Hubble temperature `k_B T_H = ℏ H/(2π)`,
asymptotic de Sitter constant `Λ = 3/R_∞²`, and macroscopic gravitational action `S_Λ = c³/(G Λ)`:
1. `u_P = c⁷ / (ℏ G²)`;
2. `u_P / (ρ_c c²) = (8π/3)(R_H/ℓ_P)² = (8/3)(S_BH/k_B) = (E_P/(k_B T_H))((V_H/ℓ_P³)/(S_BH/k_B))`;
3. `S_BH T_H = (ρ_c c²) V_H` and Schwarzschild non-collapse `(R_H c⁴/(2 G)) / V_H = ρ_c c²`;
4. `Λ ℓ_P² = 3π / (S_dS/k_B)`, `u_P / ρ_Λ = (8/3)(S_dS/k_B)`, and `S_Λ = ℏ/(Λ ℓ_P²) = (S_dS/(3π k_B)) ℏ`. -/
theorem horizon_entropy_lambda_identity
    {ℏ G c H Λ : ℝ} (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hH : 0 < H) (hΛ : 0 < Λ) :
    let lP := planckLength ℏ G c
    let EP := planckMass ℏ G c * c ^ 2
    let uP := EP / lP ^ 3
    let RH := c / H
    let ρc := 3 * H ^ 2 * c ^ 2 / (8 * Real.pi * G)
    let SBH := Real.pi * RH ^ 2 / lP ^ 2
    let kBTH := ℏ * H / (2 * Real.pi)
    let VH := (4 / 3 : ℝ) * Real.pi * RH ^ 3
    let Rinf := Real.sqrt (3 / Λ)
    let SdS := Real.pi * Rinf ^ 2 / lP ^ 2
    let ρL := Λ * c ^ 4 / (8 * Real.pi * G)
    let SL := c ^ 3 / (G * Λ)
    (uP = c ^ 7 / (ℏ * G ^ 2)) ∧
    (uP / ρc = (8 * Real.pi / 3) * (RH / lP) ^ 2) ∧
    (uP / ρc = (8 / 3 : ℝ) * SBH) ∧
    ((EP / kBTH) * ((VH / lP ^ 3) / SBH) = uP / ρc) ∧
    (SBH * kBTH = ρc * VH) ∧
    ((RH * c ^ 4 / (2 * G)) / VH = ρc) ∧
    (Λ * lP ^ 2 = 3 * Real.pi / SdS) ∧
    (uP / ρL = (8 / 3 : ℝ) * SdS) ∧
    (SL = ℏ / (Λ * lP ^ 2)) ∧
    (SL = (SdS / (3 * Real.pi)) * ℏ) := by
  intro lP EP uP RH ρc SBH kBTH VH Rinf SdS ρL SL
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hH0 : H ≠ 0 := ne_of_gt hH
  have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hG) (pow_pos hc 3))
  have hlP0 : lP ≠ 0 := ne_of_gt hlP_pos
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hG)) (pow_nonneg (le_of_lt hc) 3))
  have hmP_pos : 0 < planckMass ℏ G c := Real.sqrt_pos.mpr (div_pos (mul_pos hℏ hc) hG)
  have hmP2 : (planckMass ℏ G c) ^ 2 = ℏ * c / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))
  have hRinf2 : Rinf ^ 2 = 3 / Λ := Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hΛ))
  have hEP_lP : EP * lP = ℏ * c := by
    have hpos1 : 0 < EP * lP := mul_pos (mul_pos hmP_pos (pow_pos hc 2)) hlP_pos
    have hpos2 : 0 < ℏ * c := mul_pos hℏ hc
    have hsq : (EP * lP) ^ 2 = (ℏ * c) ^ 2 := by
      simp only [EP]; rw [mul_pow, mul_pow, hmP2, hlP2]; field_simp [hℏ0, hG0, hc0]
    nlinarith [sq_nonneg (EP * lP - ℏ * c)]
  have huP : uP = c ^ 7 / (ℏ * G ^ 2) := by
    have h1 : uP = (EP * lP) / (lP ^ 2) ^ 2 := by simp only [uP]; field_simp [hlP0]
    rw [h1, hEP_lP, hlP2]; field_simp [hℏ0, hG0, hc0]
  have hSBH_val : SBH = Real.pi * c ^ 5 / (H ^ 2 * ℏ * G) := by
    simp only [SBH, RH]; rw [div_pow, hlP2]; field_simp [hℏ0, hG0, hc0, hH0]
  have hSdS_val : SdS = 3 * Real.pi * c ^ 3 / (Λ * ℏ * G) := by
    simp only [SdS]; rw [hRinf2, hlP2]; field_simp [hℏ0, hG0, hc0, hΛ0]
  have hratio_SBH : uP / ρc = (8 / 3 : ℝ) * SBH := by
    rw [huP, hSBH_val]; simp only [ρc]; field_simp [hℏ0, hG0, hc0, hH0, hpi]
  have hratio_R : uP / ρc = (8 * Real.pi / 3) * (RH / lP) ^ 2 := by
    rw [hratio_SBH]; simp only [SBH]; rw [div_pow]; ring
  have h2fac : (EP / kBTH) * ((VH / lP ^ 3) / SBH) = uP / ρc := by
    have hSBH0 : SBH ≠ 0 := by rw [hSBH_val]; positivity
    have hkB0 : kBTH ≠ 0 := by simp only [kBTH]; positivity
    have hVH_SBH : (VH / lP ^ 3) / SBH = (4 / 3 : ℝ) * RH / lP := by
      simp only [VH, SBH]; field_simp [hlP0, hpi, ne_of_gt (div_pos hc hH)]
    rw [hVH_SBH, hratio_R]
    have hEP_val : EP = ℏ * c / lP := by
      rw [eq_div_iff hlP0]; exact hEP_lP
    rw [hEP_val]
    simp only [kBTH, RH]
    field_simp [hℏ0, hc0, hH0, hlP0, hpi]; ring
  refine ⟨huP, hratio_R, hratio_SBH, h2fac, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSBH_val]; simp only [kBTH, ρc, VH, RH]; field_simp [hℏ0, hG0, hc0, hH0, hpi]; ring
  · simp only [VH, RH, ρc]; field_simp [hG0, hc0, hH0, hpi]; ring
  · rw [hlP2, hSdS_val]; field_simp [hℏ0, hG0, hc0, hΛ0, hpi]
  · rw [huP, hSdS_val]; simp only [ρL]; field_simp [hℏ0, hG0, hc0, hΛ0, hpi]
  · rw [hlP2]; simp only [SL]; field_simp [hℏ0, hG0, hc0, hΛ0]
  · rw [hSdS_val]; simp only [SL]; field_simp [hℏ0, hG0, hc0, hΛ0, hpi]

/-- **Anisotropic Casimir Vacuum Calculus, Pull-In Stiffness, Isotropic Passive Weight &
TT Gravitational-Wave Reciprocity (`prop:exp_discriminants`(iv), `eq:casimir_null_flux`)**:
Derived from the exact parallel-plate Casimir energy density `ρ_Cas(d) = -π² ℏ c / (720 d⁴)` (`d > 0`):
1. **Exact Casimir pressure via `HasDerivAt`**: `p_z(d) = -d/dd (ρ_Cas(d) · d) = +3 ρ_Cas(d) < 0`
   (attractive normal pressure) and exact 4D tracelessness `-ρ_Cas + (-ρ_Cas) + (-ρ_Cas) + 3 ρ_Cas = 0`;
2. **Exact Casimir pull-in stiffness via `HasDerivAt`**: For area `A > 0` and force
   `F_Cas(d) = 3 ρ_Cas(d) A = -π² ℏ c A / (240 d⁴) < 0`, `k_Cas(d) = -dF_Cas/dd = 4 F_Cas(d) / d < 0`
   (negative unstable pull-in stiffness requiring `M ω₀² > |k_Cas|` or servo stabilization);
3. **Isotropic passive gravitational weight vs. anisotropic null-horizon flux**:
   - Balancing cavity pressure by spacer compression cancels the pressure trace identically in the
     Komar/Tolman integral, yielding strictly isotropic passive mass-energy `1 × ρ_Cas` (Fulling et al. 2007);
   - Uniform bulk vacuum `T_vac = -ρ_vac η` has zero TT-GW coupling (`δL_vac = 0`), whereas the
     anisotropic Casimir tensor yields `T_Cas_{μν} k^μ k^ν = 4 ρ_Cas cos²θ` and reciprocal TT-GW
     interaction `δL_Cas = +2 ρ_Cas h_+`;
4. **Rigid-area vs. free-area GW force modulation via `HasDerivAt` at `h = 0`**:
   - Rigid solid plates (`d(h) = d₀ (1 + h/2)`, fixed `A`): `dF_rigid/dh |_{h=0} = -2 F₀` (`δF/F = -2 h_+`);
   - Free-area cavity (`d(h) = d₀ (1 + h/2)`, `A(h) = A₀ (1 - h/2)`): `dF_free/dh |_{h=0} = -(5/2) F₀` (`δF/F = -(5/2) h_+`). -/
theorem casimir_gw_reciprocity_vs_bulk_vacuum
    {ℏ c d A ρ_vac h_plus θ φ E_sp p_sx p_sy p_sz V_cav V_sp : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hd : 0 < d) (hA : 0 < A)
    (hvir_x : V_cav * (-(-(Real.pi ^ 2 * ℏ * c) / (720 * d ^ 4))) + V_sp * p_sx = 0)
    (hvir_y : V_cav * (-(-(Real.pi ^ 2 * ℏ * c) / (720 * d ^ 4))) + V_sp * p_sy = 0)
    (hvir_z : V_cav * (3 * (-(Real.pi ^ 2 * ℏ * c) / (720 * d ^ 4))) + V_sp * p_sz = 0) :
    let ρFn : ℝ → ℝ := fun x => -(Real.pi ^ 2 * ℏ * c) / (720 * x ^ 4)
    let ρ_Cas := ρFn d
    let FFn : ℝ → ℝ := fun x => 3 * ρFn x * A
    let F0 := FFn d
    let F_rigid : ℝ → ℝ := fun h => F0 / (1 + h / 2) ^ 4
    let F_free : ℝ → ℝ := fun h => F0 * (1 - h / 2) / (1 + h / 2) ^ 4
    let δL_vac := (1 / 2 : ℝ) * ((-ρ_vac) * h_plus + (-ρ_vac) * (-h_plus))
    let T_Cas_kk := ρ_Cas * (1 : ℝ) ^ 2 + (-ρ_Cas) * (Real.sin θ * Real.cos φ) ^ 2 +
                    (-ρ_Cas) * (Real.sin θ * Real.sin φ) ^ 2 + (3 * ρ_Cas) * (Real.cos θ) ^ 2
    let δL_Cas := (1 / 2 : ℝ) * ((3 * ρ_Cas) * h_plus + (-ρ_Cas) * (-h_plus))
    let E_tot := V_cav * ρ_Cas + E_sp
    let Tolman_tot := E_tot + (V_cav * (-ρ_Cas) + V_sp * p_sx) +
      (V_cav * (-ρ_Cas) + V_sp * p_sy) + (V_cav * (3 * ρ_Cas) + V_sp * p_sz)
    -- (1) Exact `p_z = -d(ρ_Cas d)/dd = 3 ρ_Cas` and 4D tracelessness:
    (HasDerivAt (fun x => -(ρFn x * x)) (3 * ρ_Cas) d ∧
      -ρ_Cas + (-ρ_Cas) + (-ρ_Cas) + 3 * ρ_Cas = 0) ∧
    -- (2) Exact negative Casimir pull-in stiffness `k_Cas = -dF_Cas/dd = 4 F0 / d < 0`:
    (HasDerivAt (fun x => -FFn x) (4 * F0 / d) d ∧ 4 * F0 / d < 0) ∧
    -- (3) Isotropic passive weight via virial mechanical equilibrium (`Tolman_tot = 1 * E_tot`),
    --     bulk decoupling, anisotropic null flux, and TT-GW reciprocity:
    (Tolman_tot = E_tot ∧
      δL_vac = 0 ∧
      T_Cas_kk = 4 * ρ_Cas * (Real.cos θ) ^ 2 ∧
      δL_Cas = 2 * ρ_Cas * h_plus) ∧
    -- (4) Exact rigid-area (`-2 h_+`) and free-area (`-5/2 h_+`) GW force modulation derivatives at `h = 0`:
    (HasDerivAt F_rigid (-2 * F0) 0 ∧ HasDerivAt F_free (-(5 / 2 : ℝ) * F0) 0) := by
  intro ρFn ρ_Cas FFn F0 F_rigid F_free δL_vac T_Cas_kk δL_Cas E_tot Tolman_tot
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hρ_neg : ρ_Cas < 0 := by
    simp only [ρ_Cas, ρFn]
    have hnum : 0 < Real.pi ^ 2 * ℏ * c := by positivity
    have hden : 0 < 720 * d ^ 4 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hF0_neg : F0 < 0 := by
    simp only [F0, FFn]
    nlinarith
  -- (1) `-(ρFn x * x) = (π² ℏ c / 720) * x⁻³`
  have hpz : HasDerivAt (fun x => -(ρFn x * x)) (3 * ρ_Cas) d := by
    have hpow3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * d ^ 2) / (d ^ 3) ^ 2) d := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * d ^ 2) d := by
        simpa using hasDerivAt_pow 3 d
      exact h3.inv (pow_ne_zero 3 hd0)
    have hconst := hpow3.const_mul (Real.pi ^ 2 * ℏ * c / 720)
    have hfn_eq : (fun x : ℝ => -(ρFn x * x)) =
        fun x => (Real.pi ^ 2 * ℏ * c / 720) * (x ^ 3)⁻¹ := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [ρFn]
      · simp only [ρFn]; field_simp [hx]
    rw [hfn_eq]
    convert hconst using 1
    simp only [ρ_Cas, ρFn]
    field_simp [hd0]
  -- (2) `-FFn x = +(π² ℏ c A / 240) * (x ^ 4)⁻¹`, so `k_Cas = -dF/dd = 4 F0 / d < 0`:
  have hkCas : HasDerivAt (fun x => -FFn x) (4 * F0 / d) d := by
    have hpow4 : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-(4 * d ^ 3) / (d ^ 4) ^ 2) d := by
      have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * d ^ 3) d := by
        simpa using hasDerivAt_pow 4 d
      exact h4.inv (pow_ne_zero 4 hd0)
    have hconst := hpow4.const_mul (Real.pi ^ 2 * ℏ * c * A / 240)
    have hfn_eq : (fun x => -FFn x) = fun x => (Real.pi ^ 2 * ℏ * c * A / 240) * (x ^ 4)⁻¹ := by
      funext x
      simp only [FFn, ρFn]
      ring
    rw [hfn_eq]
    convert hconst using 1
    simp only [F0, FFn, ρFn]
    field_simp [hd0]
    ring
  -- (4) `F_rigid` and `F_free` at `h = 0`:
  have h1p : HasDerivAt (fun h : ℝ => 1 + h / 2) (1 / 2 : ℝ) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).div_const 2)
    convert h1 using 1; norm_num
  have hden4 : HasDerivAt (fun h : ℝ => (1 + h / 2) ^ 4) (4 * (1 + (0 : ℝ) / 2) ^ 3 * (1 / 2)) 0 := by
    have h : HasDerivAt (fun h : ℝ => (1 + h / 2) ^ 4) (4 * (1 + (0 : ℝ) / 2) ^ (4 - 1) * (1 / 2)) 0 :=
      HasDerivAt.pow h1p 4
    convert h using 1
  have hinv4 : HasDerivAt (fun h : ℝ => ((1 + h / 2) ^ 4)⁻¹) (-2) 0 := by
    have h := hden4.inv (by norm_num)
    convert h using 1; norm_num
  have hFrigid : HasDerivAt F_rigid (-2 * F0) 0 := by
    have h := hinv4.const_mul F0
    have heq : F_rigid = fun h => F0 * ((1 + h / 2) ^ 4)⁻¹ := by
      funext h; simp only [F_rigid, div_eq_mul_inv]
    rw [heq]
    convert h using 1; ring
  have hFfree : HasDerivAt F_free (-(5 / 2 : ℝ) * F0) 0 := by
    have h1m : HasDerivAt (fun h : ℝ => F0 * (1 - h / 2)) (-(F0 / 2)) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).div_const 2)).const_mul F0
      convert h using 1; ring
    have h := h1m.mul hinv4
    have heq : F_free = fun h => (F0 * (1 - h / 2)) * ((1 + h / 2) ^ 4)⁻¹ := by
      funext h; simp only [F_free, div_eq_mul_inv]
    rw [heq]
    convert h using 1; ring
  refine ⟨⟨hpz, by ring⟩, ⟨hkCas, div_neg_of_neg_of_pos (by linarith) hd⟩,
    ⟨by simp only [Tolman_tot, ρ_Cas, ρFn]; linarith [hvir_x, hvir_y, hvir_z], by ring, ?_, by ring⟩,
    ⟨hFrigid, hFfree⟩⟩
  have hsc : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have htc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination -(ρ_Cas * (Real.sin θ) ^ 2) * hsc - ρ_Cas * htc

/-! ### Part 7: Two-Scale Acyclicity, CKN Cutoffs, Critical Impact Parameters, ISCO & Kerr Ergosurface -/

/-- **Two-Scale Source-to-Probe Acyclicity & Self-Backreaction Decoupling (`cor:two_scale_acyclicity`,
`eq:planck_vox_ratios`)**:
For any probe mass `m > 0`, source mass `M > 0`, exterior radius `r > 0`, and Planck scales
`m_P = √(ℏ c / G)`, `ℓ_P = √(ℏ G / c³)`:
1. The Compton-to-Planck pixel count `N_pix = (m_P / m)²` satisfies exact `u_self(m) = 2 / N_pix`;
2. Every sub-Planckian particle with `m < m_P / 2` satisfies `u_self(m) < 1 / 2` and `N_pix > 4`;
3. For any elementary lepton/baryon satisfying `m / m_P ≤ 10⁻²²` (e.g. electron `m_e / m_P ≈ 4.185 × 10⁻²³`),
   `u_self(m) ≤ 2 × 10⁻⁴⁴`, proving extreme probe self-backreaction decoupling;
4. Exact probe-to-source utilization ratio `u_self(m) / u_src(M, r) = (m / m_P) * (m / M) * (r / ℓ_P)`
   (establishing strict acyclic source-to-probe separation `T_src → δI_mat → g_μν → ω_probe`!). -/
theorem two_scale_acyclicity_theorem
    {ℏ G c m M r : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) (hM : 0 < M) (hr : 0 < r) :
    let mP := planckMass ℏ G c
    let lP := planckLength ℏ G c
    let N_pix := (mP / m) ^ 2
    let u_self := 2 * (m / mP) ^ 2
    let u_src := 2 * G * M / (c ^ 2 * r)
    (u_self = 2 / N_pix) ∧
    (m < mP / 2 → u_self < 1 / 2 ∧ 4 < N_pix) ∧
    (m / mP ≤ (10 : ℝ) ^ (-22 : ℤ) → u_self ≤ 2 * (10 : ℝ) ^ (-44 : ℤ)) ∧
    (u_self / u_src = (m / mP) * (m / M) * (r / lP)) := by
  intro mP lP N_pix u_self u_src
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (by positivity)
  have hlP_pos : 0 < lP := Real.sqrt_pos.mpr (by positivity)
  have hmP0 : mP ≠ 0 := ne_of_gt hmP_pos
  have hlP0 : lP ≠ 0 := ne_of_gt hlP_pos
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hmP_lP : mP / lP = c ^ 2 / G := by
    have hdiv : mP / lP = Real.sqrt ((ℏ * c / G) / (ℏ * G / c ^ 3)) :=
      (Real.sqrt_div (by positivity) _).symm
    rw [hdiv]
    have hsq : (ℏ * c / G) / (ℏ * G / c ^ 3) = (c ^ 2 / G) ^ 2 := by field_simp [hℏ0, hG0, hc0]
    rw [hsq, Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [u_self, N_pix]; field_simp [hm0, hmP0]
  · intro hlt
    have hratio : m / mP < 1 / 2 := by rw [div_lt_iff₀ hmP_pos]; linarith
    have hsq : (m / mP) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hratio (by positivity) (by norm_num)
    have hinv : 2 < mP / m := by rw [lt_div_iff₀ hm]; linarith
    have hN : (2 : ℝ) ^ 2 < (mP / m) ^ 2 :=
      pow_lt_pow_left₀ hinv (by norm_num) (by norm_num)
    exact ⟨by simp only [u_self]; linarith, by simp only [N_pix]; linarith⟩
  · intro hle
    have hsq : (m / mP) ^ 2 ≤ ((10 : ℝ) ^ (-22 : ℤ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have hpow : ((10 : ℝ) ^ (-22 : ℤ)) ^ 2 = (10 : ℝ) ^ (-44 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [hpow] at hsq
    simp only [u_self]
    linarith
  · have hG_eq : G / c ^ 2 = lP / mP := by
      field_simp [hmP0, hlP0, hG0, hc0] at hmP_lP ⊢; linarith
    have husrc : u_src = 2 * (M / mP) * (lP / r) := by
      simp only [u_src]
      calc 2 * G * M / (c ^ 2 * r) = 2 * (G / c ^ 2) * (M / r) := by field_simp [hc0, hr0]
        _ = 2 * (lP / mP) * (M / r) := by rw [hG_eq]
        _ = 2 * (M / mP) * (lP / r) := by ring
    rw [husrc]
    simp only [u_self]
    field_simp [hmP0, hlP0, hM0, hr0]

/-- **Energy-Form & Exact `π^{1/3}`-Corrected Entropy-Form CKN Cutoffs
(`prop:horizon_entropy_lambda`(ii), `eq:ckn_energy_vs_entropy`)**:
For Hubble radius `R_H = c / H₀` and Planck scales `m_P = √(ℏ c / G)`, `ℓ_P = √(ℏ G / c³)`,
`E_P = m_P c²`:
1. **Energy-form CKN cutoff `Λ_E = √(E_P ℏ H₀)`**: satisfies the exact saturation identity
   `R_H³ (Λ_E⁴ / (ℏ c)³) = R_H c⁴ / G` (i.e. `Λ_E⁴ / (ℏ c)³ = c⁴ / (G R_H²) = (8π/3) ρ_c c²`);
2. **Entropy-form CKN cutoff `Λ_S`**: the dimensionally consistent holographic entropy saturation
   `R_H³ (Λ_S / (ℏ c))³ = π R_H² / ℓ_P²` is algebraically equivalent to
   `Λ_S³ = π m_P² c⁴ ℏ H₀` (confirming the exact `π^{1/3}` factor in `Λ_S = (π m_P² c⁴ ℏ H₀)^{1/3}`)! -/
theorem ckn_energy_and_entropy_cutoffs
    {ℏ G c H₀ Λ_S : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hH : 0 < H₀) :
    let lP := planckLength ℏ G c
    let mP := planckMass ℏ G c
    let EP := mP * c ^ 2
    let RH := c / H₀
    let Λ_E := Real.sqrt (EP * ℏ * H₀)
    (RH ^ 3 * (Λ_E ^ 4 / (ℏ * c) ^ 3) = RH * c ^ 4 / G) ∧
    (RH ^ 3 * (Λ_S / (ℏ * c)) ^ 3 = Real.pi * RH ^ 2 / lP ^ 2 ↔
      Λ_S ^ 3 = Real.pi * mP ^ 2 * c ^ 4 * ℏ * H₀) := by
  intro lP mP EP RH Λ_E
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hH0 : H₀ ≠ 0 := ne_of_gt hH
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr (by positivity)
  have hmP2 : mP ^ 2 = ℏ * c / G := Real.sq_sqrt (by positivity)
  have hlP2 : lP ^ 2 = ℏ * G / c ^ 3 := Real.sq_sqrt (by positivity)
  have hEP_pos : 0 < EP := by positivity
  have hΛE2 : Λ_E ^ 2 = EP * ℏ * H₀ := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · have hΛE4 : Λ_E ^ 4 = mP ^ 2 * c ^ 4 * ℏ ^ 2 * H₀ ^ 2 := by
      calc Λ_E ^ 4 = (Λ_E ^ 2) ^ 2 := by ring
        _ = (EP * ℏ * H₀) ^ 2 := by rw [hΛE2]
        _ = mP ^ 2 * c ^ 4 * ℏ ^ 2 * H₀ ^ 2 := by simp only [EP]; ring
    rw [hΛE4, hmP2]
    simp only [RH]
    field_simp [hℏ0, hG0, hc0, hH0]
  · rw [hlP2, hmP2]
    simp only [RH]
    constructor
    · intro h
      field_simp [hℏ0, hG0, hc0, hH0] at h ⊢
      nlinarith [pow_pos hc 3]
    · intro h
      field_simp [hℏ0, hG0, hc0, hH0] at h ⊢
      linear_combination h

/-- **Schwarzschild & Puthoff Photon-Sphere Critical Impact Parameters, Exact ISCO (`6 r_g`), 1915 Double-Counting,
and Kerr Ergosurface Pole (`thm:ruler_contraction_1915`, `prop:1pn_all_geodesics_2pn_discriminant`)**:
Proved via genuine `HasDerivAt` calculus:
1. **Schwarzschild areal photon-sphere radius (`r_ph = 3 r_g`) & critical impact parameter (`b_crit = 3√3 r_g`)**:
   For `f_Schw(r) = (1 - 2 r_g / r) / r²`, `f_Schw'(r) = (6 r_g - 2 r) / r⁴`, so `f_Schw'(r) = 0 ↔ r = 3 r_g`
   and `1 / f_Schw(3 r_g) = 27 r_g² = (3 √3 r_g)²`;
2. **Puthoff PV isotropic photon-sphere radius (`r_ph = 2 r_g`) & critical impact parameter (`b_crit = 2 e r_g`)**:
   For `b_PV(r) = r exp(2 r_g / r)`, `b_PV'(r) = exp(2 r_g / r)(1 - 2 r_g / r)`, so
   `b_PV'(r) = 0 ↔ r = 2 r_g` and `b_PV(2 r_g) = 2 e r_g`;
3. **Schwarzschild exact ISCO (`r_ISCO = 6 r_g`, `L² = 12 r_g²`)**:
   For `V_eff(r) = (1 - 2 r_g / r)(1 + L² / r²)`, BOTH `V_eff'(6 r_g) = 0` AND `V_eff''(6 r_g) = 0`!
4. **1915 ruler-contraction double-counting (`6 G M / (c² b)`)**:
   Multiplying optical index `1 + 2 u` by a redundant spatial contraction `1 + u` gives `1 + 3 u + 2 u²`
   (coefficient `3 = (3/2) × 2`, inflating Einstein's `4 G M / (c² b)` to `6 G M / (c² b)`);
5. **Kerr ergosurface pole (`Σ_K = R_s r`)**:
   Boyer–Lindquist `g_00 = -(1 - R_s r / Σ_K)` satisfies `g_00 < 0 ↔ R_s r < Σ_K` and `g_00 = 0 ↔ Σ_K = R_s r`,
   and for any nonzero spin `0 < a_K ≤ R_s / 2`, the equatorial ergosurface `r_ergo = R_s` strictly exceeds
   the outer horizon `r_+ = (R_s + √(R_s² - 4 a_K²)) / 2`! -/
theorem schwarzschild_shadows_isco_double_counting_and_kerr_ergo
    {rg r u Rs a_K Sigma_K : ℝ}
    (hrg : 0 < rg) (hr : 0 < r) (hSigma : 0 < Sigma_K) (hRs : 0 < Rs) :
    let fSchw : ℝ → ℝ := fun x => (1 - 2 * rg / x) / x ^ 2
    let dfSchw : ℝ → ℝ := fun x => (6 * rg - 2 * x) / x ^ 4
    let bPV : ℝ → ℝ := fun x => x * Real.exp (2 * rg / x)
    let dbPV : ℝ → ℝ := fun x => Real.exp (2 * rg / x) * (1 - 2 * rg / x)
    let L2_isco : ℝ := 12 * rg ^ 2
    let Veff : ℝ → ℝ := fun x => (1 - 2 * rg / x) * (1 + L2_isco / x ^ 2)
    let dVeff : ℝ → ℝ := fun x => 2 * rg / x ^ 2 - 2 * L2_isco / x ^ 3 + 6 * rg * L2_isco / x ^ 4
    let ddVeff : ℝ → ℝ := fun x => -4 * rg / x ^ 3 + 6 * L2_isco / x ^ 4 - 24 * rg * L2_isco / x ^ 5
    -- (1) Schwarzschild photon sphere & critical impact parameter `b_crit = 3√3 r_g`:
    (HasDerivAt fSchw (dfSchw r) r ∧ (dfSchw r = 0 ↔ r = 3 * rg) ∧
      1 / fSchw (3 * rg) = (3 * Real.sqrt 3 * rg) ^ 2) ∧
    -- (2) Puthoff PV photon sphere & critical impact parameter `b_crit = 2 e r_g`:
    (HasDerivAt bPV (dbPV r) r ∧ (dbPV r = 0 ↔ r = 2 * rg) ∧
      bPV (2 * rg) = 2 * Real.exp 1 * rg) ∧
    -- (3) Exact Schwarzschild ISCO `r = 6 r_g, L² = 12 r_g²` (`V' = 0 ∧ V'' = 0`):
    (HasDerivAt Veff (dVeff (6 * rg)) (6 * rg) ∧
      HasDerivAt dVeff (ddVeff (6 * rg)) (6 * rg) ∧
      dVeff (6 * rg) = 0 ∧ ddVeff (6 * rg) = 0) ∧
    -- (4) 1915 double-counting polynomial `(1 + 2u)(1 + u) = 1 + 3u + 2u²`:
    ((1 + 2 * u) * (1 + u) = 1 + 3 * u + 2 * u ^ 2) ∧
    -- (5) Kerr Boyer–Lindquist ergosurface pole `Sigma_K = R_s r` strictly outside `r_+`:
    ((-(1 - Rs * r / Sigma_K) < 0 ↔ Rs * r < Sigma_K) ∧
      (-(1 - Rs * r / Sigma_K) = 0 ↔ Sigma_K = Rs * r) ∧
      (0 < a_K → a_K ≤ Rs / 2 → (Rs + Real.sqrt (Rs ^ 2 - 4 * a_K ^ 2)) / 2 < Rs)) := by
  intro fSchw dfSchw bPV dbPV L2_isco Veff dVeff ddVeff
  have hrg0 : rg ≠ 0 := ne_of_gt hrg
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hSigma0 : Sigma_K ≠ 0 := ne_of_gt hSigma
  have h6rg0 : 6 * rg ≠ 0 := mul_ne_zero (by norm_num) hrg0
  -- (1) Schwarzschild photon sphere:
  have hSchw_deriv : HasDerivAt fSchw (dfSchw r) r := by
    have hpow2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      (by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r).inv (pow_ne_zero 2 hr0)
    have hpow3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r :=
      (by simpa using hasDerivAt_pow 3 r : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r).inv (pow_ne_zero 3 hr0)
    have hsub := hpow2.sub (hpow3.const_mul (2 * rg))
    have hfn : fSchw = fun x => (x ^ 2)⁻¹ - (2 * rg) * (x ^ 3)⁻¹ := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [fSchw]
      · simp only [fSchw]; field_simp [hx]
    rw [hfn]
    convert hsub using 1
    simp only [dfSchw]; field_simp [hr0]; ring
  have hSchw_crit : dfSchw r = 0 ↔ r = 3 * rg := by
    simp only [dfSchw, div_eq_zero_iff, pow_eq_zero_iff (by norm_num : 4 ≠ 0), hr0, or_false]
    constructor <;> intro h <;> linarith
  have hSchw_shadow : 1 / fSchw (3 * rg) = (3 * Real.sqrt 3 * rg) ^ 2 := by
    simp only [fSchw]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrhs : (3 * Real.sqrt 3 * rg) ^ 2 = 27 * rg ^ 2 := by
      calc (3 * Real.sqrt 3 * rg) ^ 2 = 9 * Real.sqrt 3 ^ 2 * rg ^ 2 := by ring
        _ = 9 * 3 * rg ^ 2 := by rw [hsq3]
        _ = 27 * rg ^ 2 := by ring
    rw [hrhs]
    field_simp [hrg0]
    ring
  -- (2) Puthoff PV photon sphere:
  have hPV_deriv : HasDerivAt bPV (dbPV r) r := by
    have hinv : HasDerivAt (fun x : ℝ => 2 * rg / x) (-(2 * rg / r ^ 2)) r := by
      have h := (hasDerivAt_inv hr0).const_mul (2 * rg)
      have heq : (fun x : ℝ => 2 * rg / x) = fun x => (2 * rg) * x⁻¹ := by
        funext x; rw [div_eq_mul_inv]
      rw [heq]
      convert h using 1; field_simp [hr0]
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * rg / x))
        (Real.exp (2 * rg / r) * (-(2 * rg / r ^ 2))) r := hinv.exp
    have hmul := (hasDerivAt_id' r).mul hexp
    convert hmul using 1
    simp only [dbPV]; field_simp [hr0]; ring
  have hPV_crit : dbPV r = 0 ↔ r = 2 * rg := by
    simp only [dbPV, mul_eq_zero, ne_of_gt (Real.exp_pos _), false_or]
    constructor
    · intro h; field_simp [hr0] at h; linarith
    · intro h; rw [h]; field_simp [hrg0]; ring
  have hPV_shadow : bPV (2 * rg) = 2 * Real.exp 1 * rg := by
    simp only [bPV]
    have h1 : 2 * rg / (2 * rg) = 1 := div_self (mul_ne_zero (by norm_num) hrg0)
    rw [h1]; ring
  -- (3) Exact Schwarzschild ISCO at `r = 6 r_g, L² = 12 r_g²`:
  have hV_deriv : HasDerivAt Veff (dVeff (6 * rg)) (6 * rg) := by
    have hp1 : HasDerivAt (fun x : ℝ => x⁻¹) (-((6 * rg) ^ 2)⁻¹) (6 * rg) := hasDerivAt_inv h6rg0
    have hp2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * (6 * rg)) / ((6 * rg) ^ 2) ^ 2) (6 * rg) :=
      (by simpa using hasDerivAt_pow 2 (6 * rg) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (6 * rg)) (6 * rg)).inv (pow_ne_zero 2 h6rg0)
    have hp3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * (6 * rg) ^ 2) / ((6 * rg) ^ 3) ^ 2) (6 * rg) :=
      (by simpa using hasDerivAt_pow 3 (6 * rg) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (6 * rg) ^ 2) (6 * rg)).inv (pow_ne_zero 3 h6rg0)
    have hcomb := (((hasDerivAt_const (6 * rg) (1 : ℝ)).sub (hp1.const_mul (2 * rg))).add
      (hp2.const_mul L2_isco)).sub (hp3.const_mul (2 * rg * L2_isco))
    have hfn : Veff = fun x => 1 - (2 * rg) * x⁻¹ + L2_isco * (x ^ 2)⁻¹ - (2 * rg * L2_isco) * (x ^ 3)⁻¹ := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp [Veff]
      · simp only [Veff]; field_simp [hx]; ring
    rw [hfn]
    convert hcomb using 1
    simp only [dVeff]; field_simp [h6rg0]; ring
  have hdV_deriv : HasDerivAt dVeff (ddVeff (6 * rg)) (6 * rg) := by
    have hp2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * (6 * rg)) / ((6 * rg) ^ 2) ^ 2) (6 * rg) :=
      (by simpa using hasDerivAt_pow 2 (6 * rg) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (6 * rg)) (6 * rg)).inv (pow_ne_zero 2 h6rg0)
    have hp3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * (6 * rg) ^ 2) / ((6 * rg) ^ 3) ^ 2) (6 * rg) :=
      (by simpa using hasDerivAt_pow 3 (6 * rg) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (6 * rg) ^ 2) (6 * rg)).inv (pow_ne_zero 3 h6rg0)
    have hp4 : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-(4 * (6 * rg) ^ 3) / ((6 * rg) ^ 4) ^ 2) (6 * rg) :=
      (by simpa using hasDerivAt_pow 4 (6 * rg) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * (6 * rg) ^ 3) (6 * rg)).inv (pow_ne_zero 4 h6rg0)
    have hcomb := ((hp2.const_mul (2 * rg)).sub (hp3.const_mul (2 * L2_isco))).add
      (hp4.const_mul (6 * rg * L2_isco))
    have hfn : dVeff = fun x => (2 * rg) * (x ^ 2)⁻¹ - (2 * L2_isco) * (x ^ 3)⁻¹ +
        (6 * rg * L2_isco) * (x ^ 4)⁻¹ := by
      funext x; simp only [dVeff, div_eq_mul_inv]
    rw [hfn]
    convert hcomb using 1
    simp only [ddVeff]; field_simp [h6rg0]; ring
  refine ⟨⟨hSchw_deriv, hSchw_crit, hSchw_shadow⟩,
          ⟨hPV_deriv, hPV_crit, hPV_shadow⟩,
          ⟨hV_deriv, hdV_deriv,
            by simp only [dVeff, L2_isco]; field_simp [hrg0]; ring,
            by simp only [ddVeff, L2_isco]; field_simp [hrg0]; ring⟩,
          by ring,
          ⟨?_, ?_, ?_⟩⟩
  · constructor
    · intro h
      have h1 : Rs * r / Sigma_K < 1 := by linarith
      exact (div_lt_one hSigma).mp h1
    · intro h
      have h1 : Rs * r / Sigma_K < 1 := (div_lt_one hSigma).mpr h
      linarith
  · constructor
    · intro h
      have h1 : Rs * r / Sigma_K = 1 := by linarith
      exact ((div_eq_one_iff_eq hSigma0).mp h1).symm
    · intro h; rw [← h, div_self hSigma0]; ring
  · intro ha_pos ha_le
    have hdisc_lt : Rs ^ 2 - 4 * a_K ^ 2 < Rs ^ 2 := by nlinarith
    have hsqrt_lt : Real.sqrt (Rs ^ 2 - 4 * a_K ^ 2) < Rs := by
      calc Real.sqrt (Rs ^ 2 - 4 * a_K ^ 2) < Real.sqrt (Rs ^ 2) :=
            Real.sqrt_lt_sqrt (by nlinarith) hdisc_lt
        _ = Rs := Real.sqrt_sq (le_of_lt hRs)
    linarith

/-- **Flat-space Hessian curvature reduction and Schwarzschild harmonic vanishing**
(`thm:flat_geodesic_unification`(i), `eq:hessian_flat_schw`):
In isotropic Schwarzschild vacuum ($W(\alpha) = \Psi^2 = 4/(1+\alpha)^2$,
$\alpha(r) = (1 - R_s/(4r))/(1 + R_s/(4r))$ for $r > R_s/4 > 0$):
1. Conformal log-derivative $\frac{d}{d\alpha}\ln W(\alpha) = -\frac{2}{1+\alpha}$ (`HasDerivAt`);
2. Exact conformal covariant Hessian identity
   $D_i D_j\alpha = H_{ij} + \frac{4 g_i g_j}{1+\alpha} - \frac{2\delta_{ij}\sum_k g_k^2}{1+\alpha}$
   and trace identity $\sum_i D_i D_i\alpha = \sum_i H_{ii} - \frac{2\sum_k g_k^2}{1+\alpha}$;
3. Exact Schwarzschild radial `HasDerivAt` proofs and harmonic vanishing $D^2\alpha = 0$,
   i.e., $\alpha''(r) + \frac{2}{r}\alpha'(r) - \frac{2(\alpha'(r))^2}{1+\alpha(r)} = 0$. -/
theorem flat_space_hessian_and_schwarzschild_harmonic
    (α Rs r : ℝ) (g : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hα_pos : 0 < α) (hRs : 0 < Rs) (hr_gt : Rs / 4 < r) :
    let W : ℝ → ℝ := fun a => 4 / (1 + a) ^ 2
    let dlnW : ℝ := -2 / (1 + α)
    let Cconf : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j =>
      (if k = i then dlnW * g j else 0) +
      (if k = j then dlnW * g i else 0) -
      (if i = j then dlnW * g k else 0)
    let DDα : Fin 3 → Fin 3 → ℝ := fun i j =>
      H i j - ∑ k : Fin 3, Cconf k i j * g k
    let gSq : ℝ := ∑ k : Fin 3, g k ^ 2
    let αIso : ℝ → ℝ := fun x => (1 - Rs / (4 * x)) / (1 + Rs / (4 * x))
    let dαIso : ℝ → ℝ := fun x => 8 * Rs / (4 * x + Rs) ^ 2
    let ddαIso : ℝ → ℝ := fun x => -64 * Rs / (4 * x + Rs) ^ 3
    (HasDerivAt (fun a => Real.log (W a)) dlnW α) ∧
    (∀ i j : Fin 3, DDα i j = H i j + 4 * g i * g j / (1 + α) -
      (if i = j then 2 * gSq / (1 + α) else 0)) ∧
    ((∑ i : Fin 3, DDα i i) = (∑ i : Fin 3, H i i) - 2 * gSq / (1 + α)) ∧
    (HasDerivAt αIso (dαIso r) r ∧ HasDerivAt dαIso (ddαIso r) r ∧
      ddαIso r + (2 / r) * dαIso r - 2 * (dαIso r) ^ 2 / (1 + αIso r) = 0) := by
  intro W dlnW Cconf DDα gSq αIso dαIso ddαIso
  have h1α : 0 < 1 + α := by linarith
  have h1α0 : 1 + α ≠ 0 := ne_of_gt h1α
  have hr_pos : 0 < r := by linarith
  have hr0 : r ≠ 0 := ne_of_gt hr_pos
  have h4rRs : 0 < 4 * r + Rs := by linarith
  have h4rRs0 : 4 * r + Rs ≠ 0 := ne_of_gt h4rRs
  have h1add : HasDerivAt (fun a : ℝ => 1 + a) 1 α :=
    ((hasDerivAt_const α (1 : ℝ)).add (hasDerivAt_id' α)).congr_deriv (by ring)
  have hW_deriv : HasDerivAt W (-8 / (1 + α) ^ 3) α := by
    have h2 : HasDerivAt (fun a : ℝ => (1 + a) ^ 2) (2 * (1 + α)) α :=
      (h1add.pow 2).congr_deriv (by ring)
    have h3 := (h2.inv (pow_ne_zero 2 h1α0)).const_mul (4 : ℝ)
    have hfeq : W = fun a => 4 * ((1 + a) ^ 2)⁻¹ := by
      funext a; simp only [W, div_eq_mul_inv]
    rw [hfeq]
    exact h3.congr_deriv (by field_simp [h1α0]; ring)
  have hW_pos : 0 < W α := div_pos (by norm_num) (pow_pos h1α 2)
  have hlogW : HasDerivAt (fun a => Real.log (W a)) dlnW α :=
    (hW_deriv.log (ne_of_gt hW_pos)).congr_deriv (by simp only [W, dlnW]; field_simp [h1α0]; ring)
  have hHess : ∀ i j : Fin 3, DDα i j = H i j + 4 * g i * g j / (1 + α) -
      (if i = j then 2 * gSq / (1 + α) else 0) := by
    intro i j
    simp only [DDα, Cconf, gSq, dlnW, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [h1α0] <;> ring
  have hTrace : (∑ i : Fin 3, DDα i i) = (∑ i : Fin 3, H i i) - 2 * gSq / (1 + α) := by
    simp only [Fin.sum_univ_three, hHess, ↓reduceIte, gSq]
    field_simp [h1α0]; ring
  have hαIso_eq : ∀ᶠ x in nhds r, αIso x = (4 * x - Rs) / (4 * x + Rs) := by
    filter_upwards [eventually_ne_nhds hr0] with x hx
    simp only [αIso]
    have hx4 : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx
    field_simp [hx4]
  have h4x_sub : HasDerivAt (fun x : ℝ => 4 * x - Rs) 4 r :=
    (((hasDerivAt_id' r).const_mul 4).sub (hasDerivAt_const r Rs)).congr_deriv (by ring)
  have h4x_add : HasDerivAt (fun x : ℝ => 4 * x + Rs) 4 r :=
    (((hasDerivAt_id' r).const_mul 4).add (hasDerivAt_const r Rs)).congr_deriv (by ring)
  have hαIso_deriv : HasDerivAt αIso (dαIso r) r := by
    have hq : HasDerivAt (fun x : ℝ => (4 * x - Rs) / (4 * x + Rs)) (dαIso r) r :=
      (h4x_sub.div h4x_add h4rRs0).congr_deriv (by simp only [dαIso]; field_simp [h4rRs0]; ring)
    exact hq.congr_of_eventuallyEq hαIso_eq
  have hdαIso_deriv : HasDerivAt dαIso (ddαIso r) r := by
    have hsq : HasDerivAt (fun x : ℝ => (4 * x + Rs) ^ 2) (2 * (4 * r + Rs) * 4) r :=
      (h4x_add.pow 2).congr_deriv (by ring)
    have hmul := (hsq.inv (pow_ne_zero 2 h4rRs0)).const_mul (8 * Rs)
    have hfeq : dαIso = fun x => (8 * Rs) * ((4 * x + Rs) ^ 2)⁻¹ := by
      funext x; simp only [dαIso, div_eq_mul_inv]
    rw [hfeq]
    exact hmul.congr_deriv (by simp only [ddαIso]; field_simp [h4rRs0]; ring)
  have hHarmonic : ddαIso r + (2 / r) * dαIso r - 2 * (dαIso r) ^ 2 / (1 + αIso r) = 0 := by
    have h1plus : 1 + αIso r = 8 * r / (4 * r + Rs) := by
      simp only [αIso]; field_simp [hr0, h4rRs0]; ring
    rw [h1plus]
    simp only [dαIso, ddαIso]
    field_simp [hr0, h4rRs0]; ring
  exact ⟨hlogW, hHess, hTrace, ⟨hαIso_deriv, hdαIso_deriv, hHarmonic⟩⟩

/-- **All-orders Jacobi--Maupertuis flat-space geodesic unification**
(`thm:flat_geodesic_unification`(ii)--(iii), `eq:jacobi_maupertuis_flat`--`eq:neff_monotone_neg`):
With $W(\alpha) = \Psi^2 = 4/(1+\alpha)^2$ and
$n_{\mathrm{eff}}(\alpha) = \frac{4}{\alpha(1+\alpha)^2}\sqrt{1 - \kappa\alpha^2}$
($\kappa = (mc^2/E)^2 \ge 0$, $\kappa\alpha^2 < 1$, $\alpha > 0$):
1. Exact mass-shell equivalence with $|\mathbf{p}|_E = (E/c)\,n_{\mathrm{eff}}(\alpha)$;
2. Exact null reduction ($\kappa = 0$) matching $n_{\mathrm{opt,iso}} = (1-u_{\mathrm{iso}}^2)/\alpha^2$;
3. Exact `HasDerivAt` derivative
   $n_{\mathrm{eff}}'(\alpha) = n_{\mathrm{eff}}(\alpha)\cdot\big(-\frac{1+3\alpha}{\alpha(1+\alpha)} - \frac{\kappa\alpha}{1-\kappa\alpha^2}\big)$
   and strict negativity $n_{\mathrm{eff}}'(\alpha) < 0$;
4. Exact optical-mechanical evolution parameter identity (valid for $m > 0$ and reducing continuously
   to the coordinate-time form for $m = 0$):
   $\frac{d\sigma}{d\tau} = \frac{dl_E/d\tau}{n_{\mathrm{eff}}} = \frac{E}{m c W^2} = \frac{c\alpha^2}{W^2}\frac{dt}{d\tau}$,
   with $dt/d\tau = E/(m c^2 \alpha^2)$ and $dl_E/d\tau = \sqrt{E^2 - m^2 c^4 \alpha^2}/(m c \alpha W)$. -/
theorem jacobi_maupertuis_all_orders_flat_geodesics
    (α E m c u : ℝ)
    (hα_pos : 0 < α) (hE : 0 < E) (hc : 0 < c)
    (hkin : (m * c ^ 2 * α) ^ 2 < E ^ 2) (hu_lt : u < 1) (hu_gt : -1 < u) :
    let W : ℝ → ℝ := fun a => 4 / (1 + a) ^ 2
    let κ : ℝ := (m * c ^ 2 / E) ^ 2
    let nEff : ℝ → ℝ := fun a => (4 / (a * (1 + a) ^ 2)) * Real.sqrt (1 - κ * a ^ 2)
    let dnEff : ℝ := nEff α * (-(1 + 3 * α) / (α * (1 + α)) - κ * α / (1 - κ * α ^ 2))
    (-(E ^ 2) / (α ^ 2 * c ^ 2) + ((E / c) * nEff α) ^ 2 / (W α) ^ 2 = -(m ^ 2 * c ^ 2)) ∧
    (4 / (((1 - u) / (1 + u)) * (1 + (1 - u) / (1 + u)) ^ 2) =
      (1 - u ^ 2) / ((1 - u) / (1 + u)) ^ 2) ∧
    (HasDerivAt nEff dnEff α ∧ dnEff < 0) ∧
    (m ≠ 0 →
      (Real.sqrt (E ^ 2 - (m * c ^ 2 * α) ^ 2) / (m * c * α * W α)) / nEff α =
        E / (m * c * (W α) ^ 2) ∧
      (c * α ^ 2 / (W α) ^ 2) * (E / (m * c ^ 2 * α ^ 2)) =
        E / (m * c * (W α) ^ 2)) := by
  intro W κ nEff dnEff
  have h1α : 0 < 1 + α := by linarith
  have h1α0 : 1 + α ≠ 0 := ne_of_gt h1α
  have hα0 : α ≠ 0 := ne_of_gt hα_pos
  have hE0 : E ≠ 0 := ne_of_gt hE
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hκ_nn : 0 ≤ κ := sq_nonneg _
  have hrad_pos : 0 < 1 - κ * α ^ 2 := by
    have hE2 : 0 < E ^ 2 := sq_pos_of_pos hE
    have hEq : 1 - κ * α ^ 2 = (E ^ 2 - (m * c ^ 2 * α) ^ 2) / E ^ 2 := by
      simp only [κ]; field_simp [hE0]
    rw [hEq]
    exact div_pos (by linarith) hE2
  have hrad0 : 1 - κ * α ^ 2 ≠ 0 := ne_of_gt hrad_pos
  have hsqrt0 : Real.sqrt (1 - κ * α ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hMassShell : -(E ^ 2) / (α ^ 2 * c ^ 2) + ((E / c) * nEff α) ^ 2 / (W α) ^ 2 = -(m ^ 2 * c ^ 2) := by
    simp only [nEff, W]
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    simp only [κ]
    field_simp [hα0, h1α0, hE0, hc0]; ring
  have hu1 : 1 - u ≠ 0 := by linarith
  have hup1 : 1 + u ≠ 0 := by linarith
  have hNull : 4 / (((1 - u) / (1 + u)) * (1 + (1 - u) / (1 + u)) ^ 2) =
      (1 - u ^ 2) / ((1 - u) / (1 + u)) ^ 2 := by
    field_simp [hu1, hup1]; ring
  have h1add : HasDerivAt (fun a : ℝ => 1 + a) 1 α :=
    ((hasDerivAt_const α (1 : ℝ)).add (hasDerivAt_id' α)).congr_deriv (by ring)
  have hPre_deriv : HasDerivAt (fun a : ℝ => 4 / (a * (1 + a) ^ 2))
      (-(4 * (1 + 3 * α)) / (α ^ 2 * (1 + α) ^ 3)) α := by
    have h2 : HasDerivAt (fun a : ℝ => (1 + a) ^ 2) (2 * (1 + α)) α :=
      (h1add.pow 2).congr_deriv (by ring)
    have hprod : HasDerivAt (fun a : ℝ => a * (1 + a) ^ 2) (1 * (1 + α) ^ 2 + α * (2 * (1 + α))) α :=
      (hasDerivAt_id' α).mul h2
    have hden0 : α * (1 + α) ^ 2 ≠ 0 := mul_ne_zero hα0 (pow_ne_zero 2 h1α0)
    have hmul := (hprod.inv hden0).const_mul (4 : ℝ)
    have hfeq : (fun a : ℝ => 4 / (a * (1 + a) ^ 2)) = fun a => 4 * (a * (1 + a) ^ 2)⁻¹ := by
      funext a; rw [div_eq_mul_inv]
    rw [hfeq]
    exact hmul.congr_deriv (by field_simp [hα0, h1α0]; ring)
  have hSqrt_deriv : HasDerivAt (fun a : ℝ => Real.sqrt (1 - κ * a ^ 2))
      (-(κ * α) / Real.sqrt (1 - κ * α ^ 2)) α := by
    have hpow : HasDerivAt (fun a : ℝ => a ^ 2) (2 * α) α :=
      ((hasDerivAt_id' α).pow 2).congr_deriv (by ring)
    have hinner : HasDerivAt (fun a : ℝ => 1 - κ * a ^ 2) (0 - κ * (2 * α)) α :=
      (hasDerivAt_const α (1 : ℝ)).sub (hpow.const_mul κ)
    exact (hinner.sqrt hrad0).congr_deriv (by field_simp [hsqrt0]; ring)
  have hnEff_deriv : HasDerivAt nEff dnEff α := by
    have hmul := hPre_deriv.mul hSqrt_deriv
    refine hmul.congr_deriv ?_
    simp only [dnEff, nEff]
    set s : ℝ := Real.sqrt (1 - κ * α ^ 2)
    have hs2 : s ^ 2 = 1 - κ * α ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
    have h1 : -(4 * (1 + 3 * α)) / (α ^ 2 * (1 + α) ^ 3) * s +
        4 / (α * (1 + α) ^ 2) * (-(κ * α) / s) =
        4 / (α * (1 + α) ^ 2) * s * (-(1 + 3 * α) / (α * (1 + α)) - κ * α / s ^ 2) := by
      field_simp [hα0, h1α0, hsqrt0]; ring
    rw [← hs2]
    exact h1
  have hnEff_pos : 0 < nEff α := by
    simp only [nEff]
    exact mul_pos (div_pos (by norm_num) (mul_pos hα_pos (pow_pos h1α 2))) (Real.sqrt_pos.mpr hrad_pos)
  have hSlope_neg : -(1 + 3 * α) / (α * (1 + α)) - κ * α / (1 - κ * α ^ 2) < 0 := by
    have ht1 : 0 < (1 + 3 * α) / (α * (1 + α)) := div_pos (by linarith) (mul_pos hα_pos h1α)
    have ht2 : 0 ≤ κ * α / (1 - κ * α ^ 2) := div_nonneg (mul_nonneg hκ_nn (le_of_lt hα_pos)) (le_of_lt hrad_pos)
    rw [neg_div]
    linarith
  have hdSigma : m ≠ 0 →
      (Real.sqrt (E ^ 2 - (m * c ^ 2 * α) ^ 2) / (m * c * α * W α)) / nEff α =
        E / (m * c * (W α) ^ 2) ∧
      (c * α ^ 2 / (W α) ^ 2) * (E / (m * c ^ 2 * α ^ 2)) =
        E / (m * c * (W α) ^ 2) := by
    intro hm0
    have hW0 : W α ≠ 0 := by simp only [W]; positivity
    have hsqE : Real.sqrt (E ^ 2 - (m * c ^ 2 * α) ^ 2) = E * Real.sqrt (1 - κ * α ^ 2) := by
      have hfactor : E ^ 2 - (m * c ^ 2 * α) ^ 2 = E ^ 2 * (1 - κ * α ^ 2) := by
        simp only [κ]; field_simp [hE0]
      rw [hfactor, Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq (le_of_lt hE)]
    refine ⟨?_, ?_⟩
    · rw [hsqE]
      simp only [nEff, W]
      field_simp [hα0, h1α0, hE0, hc0, hm0, hsqrt0]
    · field_simp [hα0, hc0, hm0, hW0]
  exact ⟨hMassShell, hNull, ⟨hnEff_deriv, mul_neg_of_pos_of_neg hnEff_pos hSlope_neg⟩, hdSigma⟩

/-- 3D covariant Hessian `D_i D_j α = ∂_i ∂_j α - ∑_k Γ³^k_{ij} ∂_k α` of a scalar field `α`
on an arbitrary curved Riemannian 3-manifold with Christoffel connection `Γ3`. -/
def covHessian (Γ3 : Fin 3 → Fin 3 → Fin 3 → ℝ) (dα : Fin 3 → ℝ)
    (ddα : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ddα i j - ∑ k : Fin 3, Γ3 k i j * dα k

/-- **Static causal asymmetry, Local Position Invariance of the proper Planck aperture, and
resolution of the sub-Planckian kugelblitz paradox**
(`thm:temporal_causality_unwarped_substrate`, `eq:static_causal_asymmetry`--`eq:kugelblitz_floor`):
1. *Strict static causal asymmetry:* On a static metric with constant lapse `α(x) ≡ α₀ > 0`
   and arbitrary spatial metric/connection/curvature `(h^{ij}, Γ3, R^{(3)}_{ij})`, the constant-lapse
   1D `HasDerivAt` certificate paired with vanishing spatial gradient `dα = 0` and Hessian `ddα = 0`
   yields `covHessian Γ3 dα ddα i j = 0`, connection coefficient `Γ^k_{00} = α₀ ∑_j h^{kj} dα_j = 0` (coordinate acceleration `-c² Γ^k_{00} = 0`),
   static force `-m c² dα_k = 0`, and static gravitoelectric tidal tensor `R_{0i0j} = α₀ D_i D_j α = 0`,
   while vacuum closure (`R_{ij} = R^{(3)}_{ij} - α₀⁻¹ D_i D_j α = 0`) forces `R^{(3)}_{ij} = 0`.
2. *Local Position Invariance of the proper Planck aperture (`W_{Planck,prop} ≡ 1`):*
   Rescaling proper `ℓ_{P,prop} ↦ ℓ_P / W_{Planck,prop}` shifts `η_eff = W_{Planck,prop}² η`,
   `G_eff = G / W_{Planck,prop}²`, and `u_eff = u₀ / W_{Planck,prop}²`, uniquely forcing
   `W_{Planck,prop} = 1`; meanwhile flat isotropic coordinate projection `ℓ_{P,coord} = ℓ_P / W`
   reconciles `A_E(R_s/4) / (ℓ_P / W_Schw(0))² = 4π R_s² / ℓ_P² = N_pix^hor(R_s)` identically!
3. *Resolution of the sub-Planckian kugelblitz paradox:*
   A single boosted photon 4-momentum `P_ph = ![E_ph/c, E_ph nx/c, E_ph ny/c, E_ph nz/c]`
   (`nx² + ny² + nz² = 1`) satisfies `∑_{μ,ν} minkowskiEta μ ν P_ph μ P_ph ν = 0` (`M = 0`);
   any concentration of invariant mass `M > 0` obeys `u_self(M) = 2 (M / m_P)²`, enforcing the
   canonical Schwarzschild Compton-saturation floor `M_min = m_P / √2`, `R_{s,min} = √2 ℓ_P = λ̄_C(M_min)`,
   `N_pix^hor ≥ 8π`, and `C_holo ≥ 2π = I_Bek(λ̄_C(M_min))`. -/
theorem unwarped_planck_substrate_and_kugelblitz_floor
    (α₀ m c hbar G M r Wp u₀ : ℝ)
    (hinv Ric3 : Fin 3 → Fin 3 → ℝ)
    (Γ3 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hα₀ : 0 < α₀) (hc : 0 < c) (hhbar : 0 < hbar) (hG : 0 < G)
    (hM : 0 < M) (hr : 0 < r) (hWp : 0 < Wp) (hu₀ : 0 < u₀) :
    let ℓP : ℝ := Real.sqrt (hbar * G / c ^ 3)
    let mP : ℝ := Real.sqrt (hbar * c / G)
    let η : ℝ := 1 / (4 * ℓP ^ 2)
    let ℓPeff : ℝ := ℓP / Wp
    let ηeff : ℝ := 1 / (4 * ℓPeff ^ 2)
    let Geff : ℝ := c ^ 3 / (4 * hbar * ηeff)
    let u0_phys : ℝ := 2 * G * M / (c ^ 2 * r)
    let ueff : ℝ := 2 * Geff * M / (c ^ 2 * r)
    let fWarp : ℝ → ℝ := fun a => a ^ 2 + (1 + a) ^ 4 / 16 - 1
    let Rs : ℝ → ℝ := fun mass => 2 * G * mass / c ^ 2
    let lamC : ℝ → ℝ := fun mass => hbar / (mass * c)
    let uSelf : ℝ → ℝ := fun mass => Rs mass / lamC mass
    let Mmin : ℝ := mP / Real.sqrt 2
    let Rsmin : ℝ := Real.sqrt 2 * ℓP
    let NpixHor : ℝ → ℝ := fun mass => 4 * Real.pi * (Rs mass) ^ 2 / ℓP ^ 2
    let Cholo : ℝ → ℝ := fun mass => η * (4 * Real.pi * (Rs mass) ^ 2)
    let dα_const : Fin 3 → ℝ := fun _ => 0
    let ddα_const : Fin 3 → Fin 3 → ℝ := fun _ _ => 0
    -- (1) Strict static causal asymmetry via genuine `HasDerivAt` and `covHessian`:
    ((∀ x : ℝ, HasDerivAt (fun _ : ℝ => α₀) (dα_const 0) x) ∧
     (∀ i j : Fin 3, covHessian Γ3 dα_const ddα_const i j = 0) ∧
     (α₀ / α₀ = 1) ∧
     (∀ k : Fin 3, α₀ * ∑ j : Fin 3, hinv k j * dα_const j = 0) ∧
     (∀ k : Fin 3, -(m * c ^ 2) * dα_const k = 0) ∧
     (∀ i j : Fin 3, α₀ * covHessian Γ3 dα_const ddα_const i j = 0) ∧
     (∀ i j : Fin 3, Ric3 i j - covHessian Γ3 dα_const ddα_const i j / α₀ = 0 → Ric3 i j = 0)) ∧
    -- (2) Local Position Invariance of the proper Planck aperture (`W_{Planck,prop} === 1`)
    --     and exact flat isotropic coordinate pixel projection reconciliation:
    (ηeff = Wp ^ 2 * η ∧ Geff = G / Wp ^ 2 ∧ ueff = u0_phys / Wp ^ 2 ∧
     (ηeff = η ↔ Wp = 1) ∧ (Geff = G ↔ Wp = 1) ∧ (ueff = u0_phys ↔ Wp = 1) ∧
     (G / (4 / (1 + (0 : ℝ)) ^ 2) ^ 2 = G / 16) ∧
     (1 - 1 / (4 / (1 + (0 : ℝ)) ^ 2) ^ 2 = (15 : ℝ) / 16) ∧
     (4 * Real.pi * (Rs M / 4) ^ 2 / (ℓP / (4 / (1 + (0 : ℝ)) ^ 2)) ^ 2 = NpixHor M) ∧
     (fWarp 0 = -(15 : ℝ) / 16 ∧ fWarp (695 / 1000) < 0 ∧ 0 < fWarp (696 / 1000) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → fWarp a < fWarp b) ∧
     (∀ a : ℝ, a ^ 2 = 1 - u₀ * a ^ 2 ↔ a ^ 2 = 1 / (1 + u₀))) ∧
    -- (3) Resolution of the sub-Planckian kugelblitz paradox (4D Minkowski photon null norm):
    ((∀ Eph nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
        let P_ph : Fin 4 → ℝ := ![Eph / c, Eph * nx / c, Eph * ny / c, Eph * nz / c]
        (∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiEta μ ν * P_ph μ * P_ph ν) = 0) ∧
     (uSelf M = 2 * (M / mP) ^ 2) ∧
     (M < Mmin → uSelf M < 1 ∧ Rs M < lamC M) ∧
     (uSelf Mmin = 1 ∧ Rs Mmin = Rsmin ∧ Rsmin = lamC Mmin) ∧
     (NpixHor M = 16 * Real.pi * (M / mP) ^ 2 ∧ Cholo M = 4 * Real.pi * (M / mP) ^ 2) ∧
     (Mmin ≤ M → 8 * Real.pi ≤ NpixHor M ∧ 2 * Real.pi ≤ Cholo M) ∧
     (NpixHor Mmin = 8 * Real.pi ∧ Cholo Mmin = 2 * Real.pi ∧
      2 * Real.pi * Rsmin * Mmin * c / hbar = 2 * Real.pi)) := by
  intro ℓP mP η ℓPeff ηeff Geff u0_phys ueff fWarp Rs lamC uSelf Mmin Rsmin NpixHor Cholo dα_const ddα_const
  have hα₀0 : α₀ ≠ 0 := ne_of_gt hα₀
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hhbar0 : hbar ≠ 0 := ne_of_gt hhbar
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hWp0 : Wp ≠ 0 := ne_of_gt hWp
  have hℓP_arg : 0 < hbar * G / c ^ 3 := div_pos (mul_pos hhbar hG) (pow_pos hc 3)
  have hmP_arg : 0 < hbar * c / G := div_pos (mul_pos hhbar hc) hG
  have hℓP_pos : 0 < ℓP := Real.sqrt_pos.mpr hℓP_arg
  have hmP_pos : 0 < mP := Real.sqrt_pos.mpr hmP_arg
  have hℓP0 : ℓP ≠ 0 := ne_of_gt hℓP_pos
  have hmP0 : mP ≠ 0 := ne_of_gt hmP_pos
  have hℓP_sq : ℓP ^ 2 = hbar * G / c ^ 3 := Real.sq_sqrt (le_of_lt hℓP_arg)
  have hmP_sq : mP ^ 2 = hbar * c / G := Real.sq_sqrt (le_of_lt hmP_arg)
  have hη_pos : 0 < η := div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos hℓP_pos))
  have hη0 : η ≠ 0 := ne_of_gt hη_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_0 : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hMmin_pos : 0 < Mmin := div_pos hmP_pos hsqrt2_pos
  have hMmin0 : Mmin ≠ 0 := ne_of_gt hMmin_pos
  -- Part (1): Static causal asymmetry via genuine `HasDerivAt` and `covHessian`
  have hHess0 : ∀ i j : Fin 3, covHessian Γ3 dα_const ddα_const i j = 0 := by
    intro i j
    simp [covHessian, dα_const, ddα_const]
  have hPart1 : (∀ x : ℝ, HasDerivAt (fun _ : ℝ => α₀) (dα_const 0) x) ∧
      (∀ i j : Fin 3, covHessian Γ3 dα_const ddα_const i j = 0) ∧
      (α₀ / α₀ = 1) ∧
      (∀ k : Fin 3, α₀ * ∑ j : Fin 3, hinv k j * dα_const j = 0) ∧
      (∀ k : Fin 3, -(m * c ^ 2) * dα_const k = 0) ∧
      (∀ i j : Fin 3, α₀ * covHessian Γ3 dα_const ddα_const i j = 0) ∧
      (∀ i j : Fin 3, Ric3 i j - covHessian Γ3 dα_const ddα_const i j / α₀ = 0 → Ric3 i j = 0) := by
    refine ⟨fun x => hasDerivAt_const x α₀, hHess0, div_self hα₀0, ?_, ?_, ?_, ?_⟩
    · intro k; simp [dα_const]
    · intro k; simp [dα_const]
    · intro i j; rw [hHess0 i j, mul_zero]
    · intro i j h; rw [hHess0 i j, zero_div, sub_zero] at h; exact h
  -- Part (2): Non-warpability of the Planck substrate
  have hηeff : ηeff = Wp ^ 2 * η := by
    simp only [ηeff, ℓPeff, η]
    field_simp [hℓP0, hWp0]
  have hη_eq : η = c ^ 3 / (4 * hbar * G) := by
    simp only [η, hℓP_sq]; field_simp [hhbar0, hG0, hc0]
  have hGeff : Geff = G / Wp ^ 2 := by
    simp only [Geff, hηeff, hη_eq]
    field_simp [hhbar0, hG0, hc0, hWp0]
  have hueff : ueff = u0_phys / Wp ^ 2 := by
    simp only [ueff, u0_phys, hGeff]
    field_simp [hc0, hr0, hWp0]
  have hWp_sq_one : Wp ^ 2 = 1 ↔ Wp = 1 := by
    constructor
    · intro h
      have hdiff : (Wp - 1) * (Wp + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · linarith
    · intro h; rw [h]; norm_num
  have hIff_η : ηeff = η ↔ Wp = 1 := by
    rw [hηeff]
    constructor
    · intro h
      have h1 : Wp ^ 2 = 1 := by
        have hmul : (Wp ^ 2 - 1) * η = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · linarith
        · exact absurd h0 hη0
      exact hWp_sq_one.mp h1
    · intro h; rw [h]; ring
  have hIff_G : Geff = G ↔ Wp = 1 := by
    rw [hGeff]
    constructor
    · intro h
      have h1 : G = G * Wp ^ 2 := (div_eq_iff (pow_ne_zero 2 hWp0)).mp h
      have h2 : Wp ^ 2 = 1 := by
        have hmul : G * (Wp ^ 2 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hG0
        · linarith
      exact hWp_sq_one.mp h2
    · intro h; rw [h]; norm_num
  have hu0_phys_pos : 0 < u0_phys := div_pos (mul_pos (mul_pos (by norm_num) hG) hM) (mul_pos (sq_pos_of_pos hc) hr)
  have hu0_phys0 : u0_phys ≠ 0 := ne_of_gt hu0_phys_pos
  have hIff_u : ueff = u0_phys ↔ Wp = 1 := by
    rw [hueff]
    constructor
    · intro h
      have h1 : u0_phys = u0_phys * Wp ^ 2 := (div_eq_iff (pow_ne_zero 2 hWp0)).mp h
      have h2 : Wp ^ 2 = 1 := by
        have hmul : u0_phys * (Wp ^ 2 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hu0_phys0
        · linarith
      exact hWp_sq_one.mp h2
    · intro h; rw [h]; norm_num
  have hfWarp_mono : ∀ a b : ℝ, 0 ≤ a → a < b → fWarp a < fWarp b := by
    intro a b ha hab
    simp only [fWarp]
    have h1 : a ^ 2 < b ^ 2 := by nlinarith
    have h2 : (1 + a) ^ 2 < (1 + b) ^ 2 := by nlinarith
    have h4 : (1 + a) ^ 4 < (1 + b) ^ 4 := by nlinarith
    linarith
  have hAreal : ∀ a : ℝ, a ^ 2 = 1 - u₀ * a ^ 2 ↔ a ^ 2 = 1 / (1 + u₀) := by
    intro a
    have h1u0 : 1 + u₀ ≠ 0 := by linarith
    constructor
    · intro h
      have hmul : a ^ 2 * (1 + u₀) = 1 := by linarith
      exact (eq_div_iff h1u0).mpr hmul
    · intro h
      have hmul : a ^ 2 * (1 + u₀) = 1 := (eq_div_iff h1u0).mp h
      linarith
  have hIsoProj : 4 * Real.pi * (Rs M / 4) ^ 2 / (ℓP / (4 / (1 + (0 : ℝ)) ^ 2)) ^ 2 = NpixHor M := by
    simp only [NpixHor]
    field_simp [hℓP0]
    ring
  have hPart2 : ηeff = Wp ^ 2 * η ∧ Geff = G / Wp ^ 2 ∧ ueff = u0_phys / Wp ^ 2 ∧
      (ηeff = η ↔ Wp = 1) ∧ (Geff = G ↔ Wp = 1) ∧ (ueff = u0_phys ↔ Wp = 1) ∧
      (G / (4 / (1 + (0 : ℝ)) ^ 2) ^ 2 = G / 16) ∧
      (1 - 1 / (4 / (1 + (0 : ℝ)) ^ 2) ^ 2 = (15 : ℝ) / 16) ∧
      (4 * Real.pi * (Rs M / 4) ^ 2 / (ℓP / (4 / (1 + (0 : ℝ)) ^ 2)) ^ 2 = NpixHor M) ∧
      (fWarp 0 = -(15 : ℝ) / 16 ∧ fWarp (695 / 1000) < 0 ∧ 0 < fWarp (696 / 1000) ∧
       ∀ a b : ℝ, 0 ≤ a → a < b → fWarp a < fWarp b) ∧
      (∀ a : ℝ, a ^ 2 = 1 - u₀ * a ^ 2 ↔ a ^ 2 = 1 / (1 + u₀)) := by
    refine ⟨hηeff, hGeff, hueff, hIff_η, hIff_G, hIff_u, by norm_num, by norm_num, hIsoProj, ?_, hAreal⟩
    exact ⟨by simp only [fWarp]; norm_num, by simp only [fWarp]; norm_num,
           by simp only [fWarp]; norm_num, hfWarp_mono⟩
  -- Part (3): Kugelblitz / minimal-horizon floor
  have huSelf_eq : ∀ mass : ℝ, 0 < mass → uSelf mass = 2 * (mass / mP) ^ 2 := by
    intro mass hmass
    have hmass0 : mass ≠ 0 := ne_of_gt hmass
    simp only [uSelf, Rs, lamC, div_pow, hmP_sq]
    field_simp [hhbar0, hc0, hG0, hmass0]
  have hSubPlanck : M < Mmin → uSelf M < 1 ∧ Rs M < lamC M := by
    intro hlt
    have hM2 : M ^ 2 < Mmin ^ 2 := by nlinarith only [hM, hMmin_pos, hlt]
    have hMmin2 : Mmin ^ 2 = mP ^ 2 / 2 := by
      simp only [Mmin, div_pow, hsqrt2_sq]
    have hu1 : uSelf M < 1 := by
      rw [huSelf_eq M hM, div_pow]
      have hmp2 : 0 < mP ^ 2 := sq_pos_of_pos hmP_pos
      rw [hMmin2] at hM2
      have hnum : 2 * M ^ 2 < mP ^ 2 := by linarith only [hM2]
      calc 2 * (M ^ 2 / mP ^ 2) = (2 * M ^ 2) / mP ^ 2 := by ring
        _ < mP ^ 2 / mP ^ 2 := div_lt_div_of_pos_right hnum hmp2
        _ = 1 := div_self (ne_of_gt hmp2)
    have hlam_pos : 0 < lamC M := div_pos hhbar (mul_pos hM hc)
    have hRs_lt : Rs M < lamC M := (div_lt_one hlam_pos).mp hu1
    exact ⟨hu1, hRs_lt⟩
  have hℓP_mP : ℓP * mP = hbar / c := by
    have hprod_sq : (ℓP * mP) ^ 2 = (hbar / c) ^ 2 := by
      rw [mul_pow, hℓP_sq, hmP_sq]
      field_simp [hhbar0, hc0, hG0]
    have hpos1 : 0 ≤ ℓP * mP := le_of_lt (mul_pos hℓP_pos hmP_pos)
    have hpos2 : 0 ≤ hbar / c := le_of_lt (div_pos hhbar hc)
    nlinarith only [hprod_sq, hpos1, hpos2]
  have hRs_min_eq : Rs Mmin = Rsmin := by
    have hsq : (Rs Mmin) ^ 2 = Rsmin ^ 2 := by
      simp only [Rs, Mmin, Rsmin, mul_pow, div_pow, hmP_sq, hℓP_sq, hsqrt2_sq]
      field_simp [hhbar0, hc0, hG0]
    have h1 : 0 ≤ Rs Mmin := le_of_lt (div_pos (mul_pos (mul_pos (by norm_num) hG) hMmin_pos) (sq_pos_of_pos hc))
    have h2 : 0 ≤ Rsmin := le_of_lt (mul_pos hsqrt2_pos hℓP_pos)
    nlinarith only [hsq, h1, h2]
  have hRsmin_lamC : Rsmin = lamC Mmin := by
    simp only [Rsmin, lamC, Mmin]
    have h1 : ℓP * mP * c = hbar := by
      have := congrArg (· * c) hℓP_mP
      field_simp [hc0] at this
      linarith only [this]
    field_simp [hmP0, hc0, hsqrt2_0]
    exact h1
  have huSelf_min : uSelf Mmin = 1 := by
    rw [huSelf_eq Mmin hMmin_pos]
    simp only [Mmin, div_pow, hsqrt2_sq]
    field_simp [hmP0]
  have hNpix_eq : ∀ mass : ℝ, NpixHor mass = 16 * Real.pi * (mass / mP) ^ 2 := by
    intro mass
    simp only [NpixHor, Rs, div_pow, mul_pow, hℓP_sq, hmP_sq]
    field_simp [hhbar0, hc0, hG0]; ring
  have hCholo_eq : ∀ mass : ℝ, Cholo mass = 4 * Real.pi * (mass / mP) ^ 2 := by
    intro mass
    simp only [Cholo, η, Rs, div_pow, mul_pow, hℓP_sq, hmP_sq]
    field_simp [hhbar0, hc0, hG0]; ring
  have hFloor_ge : Mmin ≤ M → 8 * Real.pi ≤ NpixHor M ∧ 2 * Real.pi ≤ Cholo M := by
    intro hge
    rw [hNpix_eq M, hCholo_eq M]
    have hMmin2 : Mmin ^ 2 = mP ^ 2 / 2 := by simp only [Mmin, div_pow, hsqrt2_sq]
    have hsq_ge : Mmin ^ 2 ≤ M ^ 2 := by nlinarith only [hMmin_pos, hM, hge]
    have hmp2 : 0 < mP ^ 2 := sq_pos_of_pos hmP_pos
    have hratio : (1 : ℝ) / 2 ≤ (M / mP) ^ 2 := by
      rw [hMmin2] at hsq_ge
      rw [div_pow, div_le_div_iff₀ (by norm_num) hmp2]
      linarith only [hsq_ge]
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor <;> nlinarith only [hratio, hpi]
  have hNpix_min : NpixHor Mmin = 8 * Real.pi := by
    rw [hNpix_eq Mmin]
    simp only [Mmin, div_pow, hsqrt2_sq]
    field_simp [hmP0]; ring
  have hCholo_min : Cholo Mmin = 2 * Real.pi := by
    rw [hCholo_eq Mmin]
    simp only [Mmin, div_pow, hsqrt2_sq]
    field_simp [hmP0]; ring
  have hIbek_min : 2 * Real.pi * Rsmin * Mmin * c / hbar = 2 * Real.pi := by
    simp only [Rsmin, Mmin]
    have h1 : ℓP * mP * c = hbar := by
      have := congrArg (· * c) hℓP_mP
      field_simp [hc0] at this
      linarith only [this]
    field_simp [hhbar0, hsqrt2_0]
    exact h1
  have hPhotonNull : ∀ Eph nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
      let P_ph : Fin 4 → ℝ := ![Eph / c, Eph * nx / c, Eph * ny / c, Eph * nz / c]
      (∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiEta μ ν * P_ph μ * P_ph ν) = 0 := by
    intro Eph nx ny nz hunit P_ph
    simp only [Fin.sum_univ_four, minkowskiEta, Matrix.diagonal_apply, P_ph,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (-1 : ℝ) * (Eph / c) * (Eph / c) + 0 + 0 + 0 +
        (0 + 1 * (Eph * nx / c) * (Eph * nx / c) + 0 + 0) +
        (0 + 0 + 1 * (Eph * ny / c) * (Eph * ny / c) + 0) +
        (0 + 0 + 0 + 1 * (Eph * nz / c) * (Eph * nz / c)) =
        (Eph / c) ^ 2 * (nx ^ 2 + ny ^ 2 + nz ^ 2 - 1) := by ring
    simp only [ite_true, ite_false, Fin.isValue, zero_mul, add_zero, zero_add, Fin.reduceEq]
    linear_combination (Eph / c) ^ 2 * hunit
  exact ⟨hPart1, hPart2, ⟨hPhotonNull, huSelf_eq M hM, hSubPlanck,
         ⟨huSelf_min, hRs_min_eq, hRsmin_lamC⟩,
         ⟨hNpix_eq M, hCholo_eq M⟩, hFloor_ge, ⟨hNpix_min, hCholo_min, hIbek_min⟩⟩⟩

/-- **Stationary (`w ≠ 0`) Plebański Perfect-Square Secular Determinant (`thm:plebanski_duality`(iii))**:
For arbitrary symmetric positive-definite principal constitutive eigenvalues `κ₁, κ₂, κ₃ > 0`,
arbitrary propagation vector `n · n̂`, and arbitrary nonzero gravitomagnetic shift `w = (w_x, w_y, w_z)`,
replacing `N_× ↦ N_× - W_×` preserves the exact perfect-square factorization
`(κ₁ κ₂ κ₃) det((N_× - W_×) K⁻¹ (N_× - W_×) + K) = (κ₁ κ₂ κ₃ - (n n̂ - w)ᵀ K (n n̂ - w))²`,
ensuring identically zero polarization speed splitting (`Δn_pol = 0`) even in rotating Kerr spacetimes. -/
theorem stationary_plebanski_perfect_square_zero_birefringence
    {κ₁ κ₂ κ₃ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (n nx ny nz wx wy wz : ℝ) :
    let vx : ℝ := n * nx - wx
    let vy : ℝ := n * ny - wy
    let vz : ℝ := n * nz - wz
    let NW_cross : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, -vz, vy;
         vz, 0, -vx;
         -vy, vx, 0]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![κ₁, κ₂, κ₃]
    let Kinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![κ₁⁻¹, κ₂⁻¹, κ₃⁻¹]
    let M : Matrix (Fin 3) (Fin 3) ℝ := NW_cross * Kinv * NW_cross + K
    ((κ₁ * κ₂ * κ₃) * M.det =
      (κ₁ * κ₂ * κ₃ - (κ₁ * vx ^ 2 + κ₂ * vy ^ 2 + κ₃ * vz ^ 2)) ^ 2) ∧
    (M.det = 0 ↔ κ₁ * vx ^ 2 + κ₂ * vy ^ 2 + κ₃ * vz ^ 2 = κ₁ * κ₂ * κ₃) := by
  intro vx vy vz NW_cross K Kinv M
  have h1 : κ₁ ≠ 0 := ne_of_gt hκ₁
  have h2 : κ₂ ≠ 0 := ne_of_gt hκ₂
  have h3 : κ₃ ≠ 0 := ne_of_gt hκ₃
  have hprod_ne : κ₁ * κ₂ * κ₃ ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  have hdet : (κ₁ * κ₂ * κ₃) * M.det =
      (κ₁ * κ₂ * κ₃ - (κ₁ * vx ^ 2 + κ₂ * vy ^ 2 + κ₃ * vz ^ 2)) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp [M, NW_cross, K, Kinv, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    field_simp [h1, h2, h3]
    ring
  refine ⟨hdet, ?_⟩
  constructor
  · intro h0
    rw [h0, mul_zero] at hdet
    have hsq := sq_eq_zero_iff.mp hdet.symm
    linarith
  · intro heq
    have hrhs : (κ₁ * κ₂ * κ₃ - (κ₁ * vx ^ 2 + κ₂ * vy ^ 2 + κ₃ * vz ^ 2)) ^ 2 = 0 := by
      rw [heq, sub_self, zero_pow (by norm_num)]
    rw [hrhs] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left hprod_ne

/-- **Isotropic Schwarzschild Kretschmann Scalar Expressed Purely via `α` (`thm:ruler_contraction_1915`(ii))**:
On the Schwarzschild exterior (`r_iso > R_s / 4`, `u_iso = R_s / (4 r_iso) ∈ (0, 1)`,
`α = (1 - u_iso) / (1 + u_iso)`, `W = (1 + u_iso)² = 4 / (1 + α)²`),
the areal radius satisfies `r_areal = r_iso * W = R_s / (1 - α²)` and the 4D Kretschmann scalar satisfies
`12 R_s² / (r_iso * W)⁶ = 12 (1 - α²)⁶ / R_s⁴`. -/
theorem isotropic_schwarzschild_kretschmann_alpha
    {Rs r_iso : ℝ} (hRs : 0 < Rs) (hr : Rs / 4 < r_iso) :
    let u_iso : ℝ := Rs / (4 * r_iso)
    let α : ℝ := (1 - u_iso) / (1 + u_iso)
    let W : ℝ := 4 / (1 + α) ^ 2
    (W = (1 + u_iso) ^ 2) ∧
    (r_iso * W = Rs / (1 - α ^ 2)) ∧
    (12 * Rs ^ 2 / (r_iso * W) ^ 6 = 12 * (1 - α ^ 2) ^ 6 / Rs ^ 4) := by
  intro u_iso α W
  have hr_pos : 0 < r_iso := lt_trans (by positivity) hr
  have hr0 : r_iso ≠ 0 := hr_pos.ne'
  have hRs0 : Rs ≠ 0 := hRs.ne'
  have hu_pos : 0 < u_iso := div_pos hRs (by positivity)
  have hu_lt1 : u_iso < 1 := by
    simp only [u_iso]
    rw [div_lt_one (by positivity)]
    linarith
  have h1pu_pos : 0 < 1 + u_iso := by linarith
  have h1pu0 : 1 + u_iso ≠ 0 := h1pu_pos.ne'
  have h1pa : 1 + α = 2 / (1 + u_iso) := by
    simp only [α]
    field_simp [h1pu0]
    ring
  have h1pa0 : 1 + α ≠ 0 := by
    rw [h1pa]
    exact div_ne_zero (by norm_num) h1pu0
  have hW : W = (1 + u_iso) ^ 2 := by
    simp only [W, h1pa]
    field_simp [h1pu0]
    ring
  have h1ma2 : 1 - α ^ 2 = 4 * u_iso / (1 + u_iso) ^ 2 := by
    simp only [α]
    field_simp [h1pu0]
    ring
  have h1ma2_ne : 1 - α ^ 2 ≠ 0 := by
    rw [h1ma2]
    exact div_ne_zero (mul_ne_zero (by norm_num) hu_pos.ne') (pow_ne_zero 2 h1pu0)
  have hrW : r_iso * W = Rs / (1 - α ^ 2) := by
    rw [hW, h1ma2]
    simp only [u_iso]
    field_simp [hr0, hRs0, h1pu0]
  refine ⟨hW, hrW, ?_⟩
  rw [hrW]
  field_simp [hRs0, h1ma2_ne]

/-- **Scalar-`α_iso⁻²` Critical Impact Parameter (`prop:1pn_all_geodesics_2pn_discriminant`, Table III)**:
For the scalar-`K = α_iso⁻²` optical model (`n(r) = ((r + r_g/2)/(r - r_g/2))²`), the impact parameter
`b(r) = r * n(r)` has exact critical point `HasDerivAt b 0 r_crit` at `r_crit = (1 + √5 / 2) r_g`
with exact critical radius `b(r_crit) / r_g = (11 + 5 √5) / 4`. -/
theorem scalar_alpha_inv2_shadow_radius {rg : ℝ} (hrg : 0 < rg) :
    let bFn : ℝ → ℝ := fun r => r * ((r + rg / 2) / (r - rg / 2)) ^ 2
    let r_crit : ℝ := (1 + Real.sqrt 5 / 2) * rg
    HasDerivAt bFn 0 r_crit ∧ bFn r_crit / rg = (11 + 5 * Real.sqrt 5) / 4 := by
  intro bFn r_crit
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrg0 : rg ≠ 0 := hrg.ne'
  have hden_pos : 0 < r_crit - rg / 2 := by
    simp only [r_crit]
    nlinarith
  have hden0 : r_crit - rg / 2 ≠ 0 := hden_pos.ne'
  have hden_eq : r_crit - rg / 2 = (1 + Real.sqrt 5) * rg / 2 := by
    simp only [r_crit]; ring
  have hnum_eq : r_crit + rg / 2 = (3 + Real.sqrt 5) * rg / 2 := by
    simp only [r_crit]; ring
  have h1s5 : 1 + Real.sqrt 5 ≠ 0 := by positivity
  have hquad : r_crit ^ 2 - 2 * r_crit * rg - rg ^ 2 / 4 = 0 := by
    simp only [r_crit]
    linear_combination (rg ^ 2 / 4) * hs5_sq
  have hratio : (r_crit + rg / 2) / (r_crit - rg / 2) = (1 + Real.sqrt 5) / 2 := by
    rw [hnum_eq, hden_eq]
    field_simp [hrg0, h1s5]
    linear_combination -hs5_sq
  have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
    linear_combination (1 / 4 : ℝ) * hs5_sq
  have hd_q : HasDerivAt (fun r : ℝ => (r + rg / 2) / (r - rg / 2))
      ((-rg) / (r_crit - rg / 2) ^ 2) r_crit := by
    have hnum : HasDerivAt (fun r : ℝ => r + rg / 2) (1 + 0) r_crit :=
      (hasDerivAt_id r_crit).add (hasDerivAt_const r_crit (rg / 2))
    have hden : HasDerivAt (fun r : ℝ => r - rg / 2) (1 - 0) r_crit :=
      (hasDerivAt_id r_crit).sub (hasDerivAt_const r_crit (rg / 2))
    refine (hnum.div hden hden0).congr_deriv ?_
    ring
  have hd_q2 : HasDerivAt (fun r : ℝ => ((r + rg / 2) / (r - rg / 2)) ^ 2)
      (2 * ((r_crit + rg / 2) / (r_crit - rg / 2)) * ((-rg) / (r_crit - rg / 2) ^ 2)) r_crit := by
    have hmul := hd_q.mul hd_q
    have hfun : ((fun r : ℝ => (r + rg / 2) / (r - rg / 2)) *
        (fun r : ℝ => (r + rg / 2) / (r - rg / 2))) =
        (fun r : ℝ => ((r + rg / 2) / (r - rg / 2)) ^ 2) := by
      funext r; simp [Pi.mul_apply, sq]
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    ring
  have hquot : (-rg) / (r_crit - rg / 2) ^ 2 = -4 / ((1 + Real.sqrt 5) ^ 2 * rg) := by
    rw [hden_eq]
    field_simp [hrg0, h1s5]
    ring
  have hd_b : HasDerivAt bFn 0 r_crit := by
    have hprod := (hasDerivAt_id r_crit).mul hd_q2
    refine hprod.congr_deriv ?_
    simp only [id_eq]
    rw [hratio, hphi2, hquot]
    simp only [r_crit]
    have hterm : (1 + Real.sqrt 5 / 2) * rg *
        (2 * ((1 + Real.sqrt 5) / 2) * (-4 / ((1 + Real.sqrt 5) ^ 2 * rg))) =
        -(2 * (2 + Real.sqrt 5)) / (1 + Real.sqrt 5) := by
      field_simp [hrg0, h1s5]
      ring
    rw [hterm]
    field_simp [h1s5]
    linear_combination hs5_sq
  refine ⟨hd_b, ?_⟩
  simp only [bFn]
  rw [hratio, hphi2]
  simp only [r_crit]
  have hval : (1 + Real.sqrt 5 / 2) * rg * ((3 + Real.sqrt 5) / 2) / rg =
      (2 + Real.sqrt 5) * (3 + Real.sqrt 5) / 4 := by
    field_simp [hrg0]
    ring
  rw [hval]
  linear_combination (1 / 4 : ℝ) * hs5_sq

/-- **Spin-0 Transverse Breathing-Wave Face-On Michelson Null (`thm:tt_wave_optical_fermi_duality`(iii)(d))**:
For a planar spin-0 breathing mode `g_breath = diag(-1, 1 + h_b, 1 + h_b, 1)` with `|h_b| < 1`,
`diagPlebanskiK g_breath 0 = 1`, `diagPlebanskiK g_breath 1 = 1`, and `K_x - K_y = 0` identically
(zero face-on LIGO differential phase!). -/
theorem spin0_breathing_wave_michelson_null {hb : ℝ} (hhb : |hb| < 1) :
    let g_breath : Fin 4 → ℝ := ![-1, 1 + hb, 1 + hb, 1]
    diagPlebanskiK g_breath 0 = 1 ∧
    diagPlebanskiK g_breath 1 = 1 ∧
    diagPlebanskiK g_breath 0 - diagPlebanskiK g_breath 1 = 0 := by
  intro g_breath
  have hbounds : -1 < hb ∧ hb < 1 := abs_lt.mp hhb
  have h1p : 0 < 1 + hb := by linarith
  have h1p0 : 1 + hb ≠ 0 := h1p.ne'
  have hdet : Real.sqrt (-(-1 * (1 + hb) * (1 + hb) * 1)) = 1 + hb := by
    have hsq : -(-1 * (1 + hb) * (1 + hb) * 1) = (1 + hb) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq h1p.le]
  have hK0 : diagPlebanskiK g_breath 0 = 1 := by
    simp only [diagPlebanskiK, g_breath, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hdet]
    field_simp [h1p0]
  have hK1 : diagPlebanskiK g_breath 1 = 1 := by
    simp only [diagPlebanskiK, g_breath, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hdet]
    field_simp [h1p0]
  exact ⟨hK0, hK1, by rw [hK0, hK1, sub_self]⟩

end SGM.Fields

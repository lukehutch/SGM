import SGM.Fields.BandwidthGravity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Holographic Gauss--Komar Unification, Discrete Cell-Relay Uniqueness & Stretched Horizon
(`papers/sgm_horizons.tex` — `thm:holo_gauss_unification`, `def:cell_relay`,
`thm:cell_relay_uniqueness`, `tab:relay_uniqueness`)

Formalizes Section II of `papers/sgm_horizons.tex`:
1. **Planck Scales & Minimal Kugelblitz Floor (`eq:planck_scales_recap`, `eq:kugelblitz_recap`)**:
   - Exact Planck time, energy, temperature, luminosity, energy density, and minimal kugelblitz
     horizon floor `R_{s,min} = √2 ℓ_P`, `A_min = 8π ℓ_P²`, `C_{holo,min} = 2π`, `S_min = 2π k_B`.
2. **Four-Way Gauss--Komar--Bekenstein Unification & Weak Gravity Accessibility
   (`thm:holo_gauss_unification`, `eq:four_way_gauss`, `eq:bek_to_bh_sat`, `eq:wgc_accessibility`)**:
   - Single-particle Compton aperture load `ℓ_P² / ƛ_C(M) = G M / c² = r_g` with exact `ℏ`
     cancellation.
   - Genuine `HasDerivAt` proof of the Schwarzschild exterior proper radial lapse gradient
     `α(r) α'(r) = r_g / r² = D(r)` and radius-independent Komar--Gauss flux `Φ_grav = 4π r_g`.
   - Exact Bekenstein-to-Bekenstein--Hawking identity
     `S_Bek(r) / k_B = (A(r) / (4 ℓ_P²)) (1 - α(r)²)` with `ℏ`-free utilization `u(r) = R_s / r`
     saturating to `A(R_s) / (4 ℓ_P²)` at `r = R_s`.
   - Exact Weak Gravity accessibility bounds `r_int ≥ r_g(m) ↔ α_int ≥ α_G(m)` (extremal RN)
     versus `r_int ≥ R_s(m) ↔ α_int ≥ 2 α_G(m)` (uncharged Schwarzschild horizon).
3. **Discrete Cell-Relay Saturation Uniqueness & PPN `β_PPN = 1` Selection
   (`thm:cell_relay_uniqueness`(i)--(ii), `eq:relay_G_cell`, `eq:ppn_beta_b2`,
   `tab:relay_uniqueness`)**:
   - Equating extrapolated lapse-zero radius `r_⋆ = 2 s M c² Δτ A_cell / (ℏ ℓ_c)` to Bekenstein crossing
     `r_B = M c A_cell / (2 ℏ)` uniquely fixes `Δτ = ℓ_c / (4 s c)` and
     `G = c³ A_cell / (4 ℏ) ↔ A_cell = 4 ℓ_P²`, canceling `M`, `s`, and cell-shape factor `κ_c`.
   - Exact coordinate-inversion identity `w = U - U² ⟹ β_PPN(b₂) = b₂ + 3/2` and genuine
     `HasDerivAt` proofs on all four relay profiles (`√(1 - 2w)`, `(1 - 3w)^{1/3}`, `1 - w`,
     `exp(-w)`), proving that constant Komar--Gauss flux `-α dα/dw = 1`, `β_PPN = 1`, and unit
     Mercury perihelion ratio hold uniquely for `√(1 - 2w)`.
4. **Stretched-Horizon Quartic Shell (`thm:cell_relay_uniqueness`(iii), `eq:stretched_quartic`,
   `eq:stretched_enclosure`, `eq:stretched_clearance_tolman`)**:
   - Strict monotonicity of `f(r) = r³ (r - 1)` on `[1, ∞)`, existence and uniqueness of the root
     `r_sat > 1` for every `lp_bar > 0`, exact two-sided enclosure
     `1 + lp_bar² / (1 + lp_bar²)³ < r_sat < 1 + lp_bar²`, exact Tolman temperature identity
     `T_Tol(r_sat) = (T_P / (4π)) r_sat²`, and genuine `HasDerivAt` verification of the exact
     proper-clearance antiderivative `ℓ_prop(α) = R_s [α/(1-α²) + (1/2) ln((1+α)/(1-α))]`.
-/

namespace SGM.Horizons

/-! ### Part 1: Planck Scales & Minimal Kugelblitz Floor (`eq:planck_scales_recap`, `eq:kugelblitz_recap`) -/

/-- Planck time `t_P = ℓ_P / c`. -/
noncomputable def planckTime (ℏ G c : ℝ) : ℝ :=
  SGM.Fields.planckLength ℏ G c / c

/-- Planck energy `E_P = m_P c²`. -/
noncomputable def planckEnergy (ℏ G c : ℝ) : ℝ :=
  SGM.Fields.planckMass ℏ G c * c ^ 2

/-- Planck temperature `T_P = E_P / k_B`. -/
noncomputable def planckTemp (ℏ G c kB : ℝ) : ℝ :=
  planckEnergy ℏ G c / kB

/-- Planck luminosity `L_P = c⁵ / G`. -/
noncomputable def planckLuminosity (G c : ℝ) : ℝ :=
  c ^ 5 / G

/-- Planck energy density `u_P = c⁷ / (ℏ G²)`. -/
noncomputable def planckEnergyDensity (ℏ G c : ℝ) : ℝ :=
  c ^ 7 / (ℏ * G ^ 2)

/-- Gravitational half-radius `r_g(M) = G M / c²`. -/
noncomputable def gravRadius (G c M : ℝ) : ℝ :=
  G * M / c ^ 2

/-- Schwarzschild horizon radius `R_s(M) = 2 G M / c²`. -/
noncomputable def schwarzschildRadius (G c M : ℝ) : ℝ :=
  2 * G * M / c ^ 2

/-- Proper area of a coordinate two-sphere `A(r) = 4π r²`. -/
noncomputable def sphereArea (r : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2

/-- Minimal kugelblitz collapse mass `M_min = m_P / √2` (`eq:kugelblitz_recap`). -/
noncomputable def kugelblitzMinMass (ℏ G c : ℝ) : ℝ :=
  SGM.Fields.planckMass ℏ G c / Real.sqrt 2

/-- Minimal kugelblitz horizon area `A_min = 4π R_s(M_min)²`. -/
noncomputable def kugelblitzMinArea (ℏ G c : ℝ) : ℝ :=
  sphereArea (schwarzschildRadius G c (kugelblitzMinMass ℏ G c))

/-- Minimal kugelblitz horizon entropy `S_min = 2π k_B`. -/
noncomputable def kugelblitzMinEntropy (kB : ℝ) : ℝ :=
  2 * Real.pi * kB

/-- **Minimal Kugelblitz Horizon Floor Identities (`eq:kugelblitz_recap`)**:
For `ℏ, G, c > 0`, `R_s(M_min) = √2 ℓ_P`, `A_min = 8π ℓ_P²`, `η A_min = 2π`, and
`k_B (η A_min) = S_min`. -/
theorem kugelblitz_floor_identities {ℏ G c : ℝ} (kB : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) :
    schwarzschildRadius G c (kugelblitzMinMass ℏ G c) =
        Real.sqrt 2 * SGM.Fields.planckLength ℏ G c ∧
      kugelblitzMinArea ℏ G c = 8 * Real.pi * (SGM.Fields.planckLength ℏ G c) ^ 2 ∧
      SGM.Fields.holoCapacityDensity ℏ G c * kugelblitzMinArea ℏ G c = 2 * Real.pi ∧
      kB * (SGM.Fields.holoCapacityDensity ℏ G c * kugelblitzMinArea ℏ G c) =
        kugelblitzMinEntropy kB := by
  have h_rs : schwarzschildRadius G c (kugelblitzMinMass ℏ G c) =
      Real.sqrt 2 * SGM.Fields.planckLength ℏ G c := by
    have h_lhs_nn : 0 ≤ schwarzschildRadius G c (kugelblitzMinMass ℏ G c) := by
      dsimp only [schwarzschildRadius, kugelblitzMinMass, SGM.Fields.planckMass]
      positivity
    have h_rhs_nn : 0 ≤ Real.sqrt 2 * SGM.Fields.planckLength ℏ G c := by
      dsimp only [SGM.Fields.planckLength]
      positivity
    rw [← sq_eq_sq₀ h_lhs_nn h_rhs_nn]
    dsimp only [schwarzschildRadius, kugelblitzMinMass, SGM.Fields.planckMass,
      SGM.Fields.planckLength]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmP : (Real.sqrt (ℏ * c / G)) ^ 2 = ℏ * c / G := Real.sq_sqrt (by positivity)
    have hlP : (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 = ℏ * G / c ^ 3 := Real.sq_sqrt (by positivity)
    have hG0 : G ≠ 0 := hG.ne'
    have hc0 : c ≠ 0 := hc.ne'
    calc
      (2 * G * (Real.sqrt (ℏ * c / G) / Real.sqrt 2) / c ^ 2) ^ 2
          = 4 * G ^ 2 * (Real.sqrt (ℏ * c / G)) ^ 2 / ((Real.sqrt 2) ^ 2 * c ^ 4) := by ring
      _ = 4 * G ^ 2 * (ℏ * c / G) / (2 * c ^ 4) := by rw [hmP, h2]
      _ = 2 * (ℏ * G / c ^ 3) := by field_simp; ring
      _ = (Real.sqrt 2) ^ 2 * (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 := by rw [h2, hlP]
      _ = (Real.sqrt 2 * Real.sqrt (ℏ * G / c ^ 3)) ^ 2 := by ring
  have h_area : kugelblitzMinArea ℏ G c = 8 * Real.pi * (SGM.Fields.planckLength ℏ G c) ^ 2 := by
    dsimp only [kugelblitzMinArea, sphereArea]
    rw [h_rs]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      4 * Real.pi * (Real.sqrt 2 * SGM.Fields.planckLength ℏ G c) ^ 2
          = 4 * Real.pi * ((Real.sqrt 2) ^ 2 * (SGM.Fields.planckLength ℏ G c) ^ 2) := by ring
      _ = 8 * Real.pi * (SGM.Fields.planckLength ℏ G c) ^ 2 := by rw [h2]; ring
  have h_cap : SGM.Fields.holoCapacityDensity ℏ G c * kugelblitzMinArea ℏ G c = 2 * Real.pi := by
    rw [h_area]
    dsimp only [SGM.Fields.holoCapacityDensity, SGM.Fields.vacThroughput, SGM.Fields.planckLength]
    rw [Real.sq_sqrt (by positivity)]
    have hℏ0 : ℏ ≠ 0 := hℏ.ne'
    have hG0 : G ≠ 0 := hG.ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  refine ⟨h_rs, h_area, h_cap, ?_⟩
  rw [h_cap, kugelblitzMinEntropy]
  ring

/-! ### Part 2: Four-Way Gauss--Komar--Bekenstein Unification & Weak Gravity Accessibility -/

/-- Exterior Schwarzschild static clock factor `α(r) = √(1 - 2 G M / (c² r))`. -/
noncomputable def schwarzschildClock (G c M r : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * G * M / (c ^ 2 * r))

/-- Area-normalized Komar--Gauss flux density `D(r) = G M / (c² r²)`. -/
noncomputable def komarFluxDensity (G c M r : ℝ) : ℝ :=
  G * M / (c ^ 2 * r ^ 2)

/-- Total Komar--Gauss flux across `S²(r)`, `Φ_grav(r) = A(r) D(r)`. -/
noncomputable def komarTotalFlux (G c M r : ℝ) : ℝ :=
  sphereArea r * komarFluxDensity G c M r

/-- Bekenstein entropy bound in nats `S_Bek(r) / k_B = 2π r (M c²) / (ℏ c)`. -/
noncomputable def bekensteinEntropyOverKB (ℏ c M r : ℝ) : ℝ :=
  2 * Real.pi * r * (M * c ^ 2) / (ℏ * c)

/-- Dimensionless gravitational self-coupling `α_G(m) = G m² / (ℏ c)`. -/
noncomputable def gravCoupling (ℏ G c m : ℝ) : ℝ :=
  G * m ^ 2 / (ℏ * c)

/-- Characteristic classical interaction radius `r_int = α' ℏ / (m c)`. -/
noncomputable def interactionRadius (ℏ c m alpha_int : ℝ) : ℝ :=
  alpha_int * ℏ / (m * c)

/-- **Compton Aperture Load Equals Gravitational Radius (`thm:holo_gauss_unification`(i))**:
`ℓ_P² / (ℏ / (M c)) = G M / c² = r_g(M)`, canceling `ℏ` identically. -/
theorem compton_aperture_load_eq_grav_radius {ℏ G c : ℝ} (M : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) :
    (SGM.Fields.planckLength ℏ G c) ^ 2 / (ℏ / (M * c)) = gravRadius G c M := by
  dsimp only [SGM.Fields.planckLength, gravRadius]
  rw [Real.sq_sqrt (by positivity)]
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

/-- **Schwarzschild Exterior Proper Lapse Gradient & Komar Flux (`thm:holo_gauss_unification`(i))**:
For `r > 0` outside the Schwarzschild horizon (`2 G M < c² r`), `α(r)` is differentiable with
`α'(r) = r_g / (r² α(r))` and proper radial lapse gradient `dα/dr_prop = α(r) α'(r) = D(r)`. -/
theorem hasDerivAt_schwarzschildClock_komar_flux (G M : ℝ) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hsub : 2 * G * M < c ^ 2 * r) :
    HasDerivAt (schwarzschildClock G c M)
        (gravRadius G c M / (r ^ 2 * schwarzschildClock G c M r)) r ∧
      schwarzschildClock G c M r *
          (gravRadius G c M / (r ^ 2 * schwarzschildClock G c M r)) =
        komarFluxDensity G c M r := by
  have hc2r : 0 < c ^ 2 * r := by positivity
  have hrad_pos : 0 < 1 - 2 * G * M / (c ^ 2 * r) := by
    rw [sub_pos, div_lt_one hc2r]
    exact hsub
  have hclock_pos : 0 < schwarzschildClock G c M r := Real.sqrt_pos.mpr hrad_pos
  have hc0 : c ≠ 0 := hc.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hclock0 : schwarzschildClock G c M r ≠ 0 := hclock_pos.ne'
  have h_inner : HasDerivAt (fun x => 1 - 2 * G * M / (c ^ 2 * x))
      ((2 * G * M / c ^ 2) * (r ^ 2)⁻¹) r := by
    have h1 := (hasDerivAt_inv hr0).const_mul (2 * G * M / c ^ 2)
    have h2 : HasDerivAt (fun x => 1 - (2 * G * M / c ^ 2) * x⁻¹)
        (0 - (2 * G * M / c ^ 2) * -(r ^ 2)⁻¹) r := (hasDerivAt_const r (1 : ℝ)).sub h1
    have h_fn : (fun x => 1 - (2 * G * M / c ^ 2) * x⁻¹) =
        (fun x => 1 - 2 * G * M / (c ^ 2 * x)) := by
      ext x
      ring
    rw [h_fn] at h2
    exact h2.congr_deriv (by ring)
  have h_sqrt := h_inner.sqrt hrad_pos.ne'
  refine ⟨?_, ?_⟩
  · unfold schwarzschildClock gravRadius
    exact h_sqrt.congr_deriv (by field_simp)
  · dsimp only [gravRadius, komarFluxDensity]
    field_simp

/-- **Radius-Independent Komar--Gauss Surface Flux (`eq:four_way_gauss`)**:
For every `r ≠ 0`, `Φ_grav(r) = A(r) D(r) = 4π r_g(M)` is independent of `r`. -/
theorem komar_total_flux_radius_independent (G c M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    komarTotalFlux G c M r = 4 * Real.pi * gravRadius G c M := by
  dsimp only [komarTotalFlux, sphereArea, komarFluxDensity, gravRadius]
  field_simp

/-- **Four-Way Gauss--Komar--Bekenstein Unification & Horizon Saturation (`eq:four_way_gauss`,
`eq:bek_to_bh_sat`)**:
`S_Bek(r) / k_B = (A(r) / (4 ℓ_P²)) (R_s / r) = (A(r) / (4 ℓ_P²)) (1 - α(r)²)` with `ℏ`-free
capacity utilization `R_s / r`, saturating identically to `A(R_s) / (4 ℓ_P²)` at `r = R_s`. -/
theorem four_way_gauss_bekenstein_unification {ℏ G c M r : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hM : 0 < M) (hr : 0 < r)
    (hsub : 2 * G * M ≤ c ^ 2 * r) :
    bekensteinEntropyOverKB ℏ c M r / SGM.Fields.holoScreenCapacity ℏ G c r =
        schwarzschildRadius G c M / r ∧
      schwarzschildRadius G c M / r = 1 - (schwarzschildClock G c M r) ^ 2 ∧
      bekensteinEntropyOverKB ℏ c M r =
        (sphereArea r / (4 * (SGM.Fields.planckLength ℏ G c) ^ 2)) *
          (1 - (schwarzschildClock G c M r) ^ 2) ∧
      schwarzschildClock G c M (schwarzschildRadius G c M) = 0 ∧
      bekensteinEntropyOverKB ℏ c M (schwarzschildRadius G c M) =
        sphereArea (schwarzschildRadius G c M) /
          (4 * (SGM.Fields.planckLength ℏ G c) ^ 2) := by
  have hc2r : 0 < c ^ 2 * r := by positivity
  have hrad_nn : 0 ≤ 1 - 2 * G * M / (c ^ 2 * r) := by
    rw [sub_nonneg, div_le_one hc2r]
    exact hsub
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : bekensteinEntropyOverKB ℏ c M r / SGM.Fields.holoScreenCapacity ℏ G c r =
      schwarzschildRadius G c M / r := by
    dsimp only [bekensteinEntropyOverKB, SGM.Fields.holoScreenCapacity,
      SGM.Fields.holoCapacityDensity, SGM.Fields.vacThroughput, schwarzschildRadius]
    rw [hlP_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have h2 : schwarzschildRadius G c M / r = 1 - (schwarzschildClock G c M r) ^ 2 := by
    dsimp only [schwarzschildRadius, schwarzschildClock]
    rw [Real.sq_sqrt hrad_nn]
    field_simp
    ring
  have h3 : bekensteinEntropyOverKB ℏ c M r =
      (sphereArea r / (4 * (SGM.Fields.planckLength ℏ G c) ^ 2)) *
        (1 - (schwarzschildClock G c M r) ^ 2) := by
    rw [← h2]
    dsimp only [bekensteinEntropyOverKB, sphereArea, schwarzschildRadius]
    rw [hlP_sq]
    field_simp
  have h4 : schwarzschildClock G c M (schwarzschildRadius G c M) = 0 := by
    dsimp only [schwarzschildClock, schwarzschildRadius]
    have h_zero : 1 - 2 * G * M / (c ^ 2 * (2 * G * M / c ^ 2)) = 0 := by
      field_simp
      ring
    rw [h_zero, Real.sqrt_zero]
  have h5 : bekensteinEntropyOverKB ℏ c M (schwarzschildRadius G c M) =
      sphereArea (schwarzschildRadius G c M) /
        (4 * (SGM.Fields.planckLength ℏ G c) ^ 2) := by
    dsimp only [bekensteinEntropyOverKB, sphereArea, schwarzschildRadius]
    rw [hlP_sq]
    field_simp
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Assigned Holographic Capacity vs. Transient Causal Aperture Throughput (`thm:holo_gauss_unification`(ii))**:
At one nat per four Planck areas per Planck time `t_P = ℓ_P / c`, the maximum surface information
flux density `i_max = η / t_P = c / (4 ℓ_P³) = c² / (4 Φ_vac ℓ_P)` (SI units `m⁻² s⁻¹`)
integrates over `A(r)` to `π c r² / ℓ_P³` (SI units `s⁻¹`). -/
theorem causal_aperture_throughput_identity {ℏ G c : ℝ} (r : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) :
    SGM.Fields.holoCapacityDensity ℏ G c / planckTime ℏ G c =
        c / (4 * (SGM.Fields.planckLength ℏ G c) ^ 3) ∧
      SGM.Fields.holoCapacityDensity ℏ G c / planckTime ℏ G c =
        c ^ 2 / (4 * SGM.Fields.vacThroughput ℏ G c * SGM.Fields.planckLength ℏ G c) ∧
      (SGM.Fields.holoCapacityDensity ℏ G c / planckTime ℏ G c) * sphereArea r =
        Real.pi * c * r ^ 2 / (SGM.Fields.planckLength ℏ G c) ^ 3 := by
  have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h_eta : SGM.Fields.holoCapacityDensity ℏ G c =
      1 / (4 * (SGM.Fields.planckLength ℏ G c) ^ 2) := by
    dsimp only [SGM.Fields.holoCapacityDensity, SGM.Fields.vacThroughput]
    rw [hlP_sq]
    field_simp
  have h1 : SGM.Fields.holoCapacityDensity ℏ G c / planckTime ℏ G c =
      c / (4 * (SGM.Fields.planckLength ℏ G c) ^ 3) := by
    rw [h_eta]
    dsimp only [planckTime]
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · dsimp only [SGM.Fields.holoCapacityDensity, planckTime]
    field_simp
  · rw [h1]
    dsimp only [sphereArea]
    field_simp

/-- **Holographic Weak-Gravity Accessibility Bounds (`thm:holo_gauss_unification`(iii),
`eq:wgc_accessibility`)**:
`α_G(m) = (m / m_P)²`, keeping `r_int = α' ℏ / (m c)` outside `r_g(m)` is equivalent to
`α' ≥ α_G(m)` (extremal RN / WGC bound), and keeping `r_int` outside `R_s(m) = 2 r_g(m)` is
equivalent to `α' ≥ 2 α_G(m)`. -/
theorem weak_gravity_accessibility_bounds {ℏ G c m : ℝ} (alpha_int : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) :
    gravCoupling ℏ G c m = (m / SGM.Fields.planckMass ℏ G c) ^ 2 ∧
      (gravRadius G c m ≤ interactionRadius ℏ c m alpha_int ↔
        gravCoupling ℏ G c m ≤ alpha_int) ∧
      (schwarzschildRadius G c m ≤ interactionRadius ℏ c m alpha_int ↔
        2 * gravCoupling ℏ G c m ≤ alpha_int) := by
  have hmP_sq : (SGM.Fields.planckMass ℏ G c) ^ 2 = ℏ * c / G := by
    dsimp only [SGM.Fields.planckMass]
    exact Real.sq_sqrt (by positivity)
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h1 : gravCoupling ℏ G c m = (m / SGM.Fields.planckMass ℏ G c) ^ 2 := by
    rw [div_pow, hmP_sq]
    dsimp only [gravCoupling]
    field_simp
  have hmc_pos : 0 < m * c := mul_pos hm hc
  have hhc_pos : 0 < ℏ * c := mul_pos hℏ hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have h2 : gravRadius G c m ≤ interactionRadius ℏ c m alpha_int ↔
      gravCoupling ℏ G c m ≤ alpha_int := by
    dsimp only [gravRadius, interactionRadius, gravCoupling]
    rw [div_le_div_iff₀ hc2_pos hmc_pos, div_le_iff₀ hhc_pos]
    constructor <;> intro h
    · have h_mul : G * m * (m * c) ≤ alpha_int * ℏ * c ^ 2 := h
      have h_eq1 : G * m ^ 2 * (ℏ * c) * c = G * m * (m * c) * (ℏ * c) := by ring
      have h_eq2 : alpha_int * (ℏ * c) * (ℏ * c) * c = alpha_int * ℏ * c ^ 2 * (ℏ * c) := by ring
      have h_step : G * m * (m * c) / c ≤ alpha_int * ℏ * c ^ 2 / c :=
        div_le_div_of_nonneg_right h_mul hc.le
      have hs1 : G * m * (m * c) / c = G * m ^ 2 := by field_simp
      have hs2 : alpha_int * ℏ * c ^ 2 / c = alpha_int * (ℏ * c) := by field_simp
      linarith
    · have h_step : G * m ^ 2 * c ≤ alpha_int * (ℏ * c) * c :=
        mul_le_mul_of_nonneg_right h hc.le
      linarith
  have h3 : schwarzschildRadius G c m ≤ interactionRadius ℏ c m alpha_int ↔
      2 * gravCoupling ℏ G c m ≤ alpha_int := by
    dsimp only [schwarzschildRadius, interactionRadius, gravCoupling]
    rw [div_le_div_iff₀ hc2_pos hmc_pos, ← mul_div_assoc, div_le_iff₀ hhc_pos]
    constructor <;> intro h
    · have h_step : 2 * G * m * (m * c) / c ≤ alpha_int * ℏ * c ^ 2 / c :=
        div_le_div_of_nonneg_right h hc.le
      have hs1 : 2 * G * m * (m * c) / c = 2 * (G * m ^ 2) := by field_simp
      have hs2 : alpha_int * ℏ * c ^ 2 / c = alpha_int * (ℏ * c) := by field_simp
      linarith
    · have h_step : 2 * (G * m ^ 2) * c ≤ alpha_int * (ℏ * c) * c :=
        mul_le_mul_of_nonneg_right h hc.le
      linarith
  exact ⟨h1, h2, h3⟩

/-! ### Part 3: Discrete Cell-Relay Saturation Uniqueness & PPN `β_PPN = 1` Selection -/

/-- Discrete cell-relay extrapolated lapse-zero radius `r_⋆ = 2 s M c² Δτ A_cell / (ℏ ℓ_c)` (`eq:relay_profile`). -/
noncomputable def relayFailureRadius (ℏ c s M dtau A_cell lc : ℝ) : ℝ :=
  2 * s * M * c ^ 2 * dtau * A_cell / (ℏ * lc)

/-- One-nat-per-cell Bekenstein crossing radius `r_B = M c A_cell / (2 ℏ)` (`thm:cell_relay_uniqueness`(i)). -/
noncomputable def bekensteinCrossingRadius (ℏ c M A_cell : ℝ) : ℝ :=
  M * c * A_cell / (2 * ℏ)

/-- **Cell-Relay Proper-Tick Uniqueness (`thm:cell_relay_uniqueness`(i), `eq:relay_G_cell`)**:
Equating `r_⋆ = r_B` eliminates `M`, `A_cell`, and `ℏ` identically and fixes `Δτ = ℓ_c / (4 s c)`. -/
theorem cell_relay_tick_uniqueness {ℏ c s M A_cell lc : ℝ} (dtau : ℝ)
    (hℏ : 0 < ℏ) (hc : 0 < c) (hs : 0 < s) (hM : 0 < M)
    (hA : 0 < A_cell) (hlc : 0 < lc) :
    relayFailureRadius ℏ c s M dtau A_cell lc = bekensteinCrossingRadius ℏ c M A_cell ↔
      dtau = lc / (4 * s * c) := by
  dsimp only [relayFailureRadius, bekensteinCrossingRadius]
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have hA0 : A_cell ≠ 0 := hA.ne'
  have hlc0 : lc ≠ 0 := hlc.ne'
  constructor <;> intro h
  · apply mul_left_cancel₀ (show 4 * s * M * c ^ 2 * A_cell ≠ 0 by positivity)
    have h_clear : 2 * s * M * c ^ 2 * dtau * A_cell * (2 * ℏ) =
        M * c * A_cell * (ℏ * lc) := by
      exact (div_eq_div_iff (by positivity) (by positivity)).mp h
    have h_div : 2 * s * M * c ^ 2 * dtau * A_cell * (2 * ℏ) / ℏ =
        M * c * A_cell * (ℏ * lc) / ℏ := by rw [h_clear]
    field_simp at h_div ⊢
    linarith
  · rw [h]
    field_simp
    ring

/-- **Cell-Relay Planck-Area Uniqueness & Convention Independence (`eq:relay_G_cell`)**:
Equating `r_B = R_s(M)` fixes `G = c³ A_cell / (4 ℏ) ↔ A_cell = 4 ℓ_P²`, independently of both
the directional share `s` and the cell-shape factor `κ_c` in `A_cell = κ_c ℓ_c²`. -/
theorem cell_relay_planck_area_uniqueness {ℏ G c M s kappa_c lc : ℝ} (A_cell : ℝ)
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hM : 0 < M)
    (hs : 0 < s) (hk : 0 < kappa_c) (hlc : 0 < lc) :
    (bekensteinCrossingRadius ℏ c M A_cell = schwarzschildRadius G c M ↔
        G = c ^ 3 * A_cell / (4 * ℏ)) ∧
      (G = c ^ 3 * A_cell / (4 * ℏ) ↔
        A_cell = 4 * (SGM.Fields.planckLength ℏ G c) ^ 2) ∧
      relayFailureRadius ℏ c s M (lc / (4 * s * c)) (kappa_c * lc ^ 2) lc =
        bekensteinCrossingRadius ℏ c M (kappa_c * lc ^ 2) := by
  have hlP_sq : (SGM.Fields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hℏ0 : ℏ ≠ 0 := hℏ.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hM0 : M ≠ 0 := hM.ne'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bekensteinCrossingRadius, schwarzschildRadius]
    constructor <;> intro h
    · have h_cl := (div_eq_div_iff (by positivity) (by positivity)).mp h
      field_simp
      apply mul_left_cancel₀ hM0
      linear_combination -h_cl
    · rw [h]
      field_simp
      ring
  · rw [hlP_sq]
    constructor <;> intro h <;> (rw [h]; field_simp)
  · exact (cell_relay_tick_uniqueness (lc / (4 * s * c)) hℏ hc hs hM (by positivity) hlc).mpr rfl

/-- Exact PPN nonlinearity parameter `β_PPN(b₂) = b₂ + 3/2` for `g_rr = α(r)⁻²` and
`α(r) = 1 - u + b₂ u² + O(u³)` (`eq:ppn_beta_b2`). -/
noncomputable def ppnBetaFromB2 (b2 : ℝ) : ℝ :=
  b2 + 3 / 2

/-- Mercury perihelion precession ratio `(2 + 2 γ_PPN - β_PPN) / 3` at `γ_PPN = 1`. -/
noncomputable def perihelionRatioFromBeta (beta_ppn : ℝ) : ℝ :=
  (4 - beta_ppn) / 3

/-- Relay Profile 1 (areal, coordinate-time additive): `α₁(u) = √(1 - 2u)`. -/
noncomputable def relayProfile1 (u : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * u)

/-- Relay Profile 2 (proper-distance stepping): `α₂(u) = (1 - 3u)^{1/3}`. -/
noncomputable def relayProfile2 (u : ℝ) : ℝ :=
  (1 - 3 * u) ^ ((1 : ℝ) / 3)

/-- Relay Profile 3 (proper-time demand): `α₃(u) = 1 - u`. -/
noncomputable def relayProfile3 (u : ℝ) : ℝ :=
  1 - u

/-- Relay Profile 4 (areal multiplicative clock): `α₄(u) = exp(-u)`. -/
noncomputable def relayProfile4 (u : ℝ) : ℝ :=
  Real.exp (-u)

/-- **Isotropic Coordinate Inversion & PPN `β_PPN(b₂) = b₂ + 3/2` Identity (`eq:ppn_beta_b2`)**:
Substituting `u = U - U²` into `(1 - u + b₂ u²)²` yields `1 - 2 U + 2 β_PPN(b₂) U² + O(U³)`
identically, with `β_PPN(b₂) = 1 ↔ b₂ = -1/2` and perihelion ratio `(5 - 2 b₂) / 6`. -/
theorem isotropic_inversion_ppn_beta_identity (b2 U : ℝ) :
    (1 - (U - U ^ 2) + b2 * (U - U ^ 2) ^ 2) ^ 2 =
        1 - 2 * U + 2 * ppnBetaFromB2 b2 * U ^ 2 +
          U ^ 3 * (-2 - 6 * b2 + (1 + 8 * b2 + b2 ^ 2) * U -
            (6 * b2 + 4 * b2 ^ 2) * U ^ 2 + (2 * b2 + 6 * b2 ^ 2) * U ^ 3 -
            4 * b2 ^ 2 * U ^ 4 + b2 ^ 2 * U ^ 5) ∧
      (ppnBetaFromB2 b2 = 1 ↔ b2 = -1 / 2) ∧
      perihelionRatioFromBeta (ppnBetaFromB2 b2) = (5 - 2 * b2) / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ppnBetaFromB2]
    ring
  · dsimp only [ppnBetaFromB2]
    constructor <;> intro h <;> linarith
  · dsimp only [perihelionRatioFromBeta, ppnBetaFromB2]
    ring

/-- **Relay Profile 1 (`√(1 - 2u)`) Calculus & Exact Komar--Gauss Flux (`tab:relay_uniqueness`)**:
For `u < 1/2`, `α₁'(u) = -1 / α₁(u)`, normalized Komar--Gauss flux `-α₁(u) α₁'(u) = 1` is constant,
`β_PPN(-1/2) = 1`, and perihelion ratio equals `1`. -/
theorem hasDerivAt_relayProfile1_komar_flux {u : ℝ} (hu : u < 1 / 2) :
    HasDerivAt relayProfile1 (-1 / relayProfile1 u) u ∧
      -relayProfile1 u * (-1 / relayProfile1 u) = 1 ∧
      (1 - u - (1 / 2) * u ^ 2) ^ 2 - (1 - 2 * u) = u ^ 3 * (1 + (1 / 4) * u) ∧
      ppnBetaFromB2 (-1 / 2) = 1 ∧
      perihelionRatioFromBeta (ppnBetaFromB2 (-1 / 2)) = 1 := by
  have hpos : 0 < 1 - 2 * u := by linarith
  have hclock_pos : 0 < relayProfile1 u := Real.sqrt_pos.mpr hpos
  have hclock0 : relayProfile1 u ≠ 0 := hclock_pos.ne'
  have h_lin : HasDerivAt (fun x => 1 - 2 * x) (-2) u := by
    have h : HasDerivAt (fun x => 1 - 2 * id x) (0 - 2 * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 2)
    exact h.congr_deriv (by ring)
  have h_sqrt := h_lin.sqrt hpos.ne'
  refine ⟨?_, ?_, by ring, ?_, ?_⟩
  · unfold relayProfile1
    exact h_sqrt.congr_deriv (by ring)
  · field_simp
  · dsimp only [ppnBetaFromB2]
    norm_num
  · dsimp only [perihelionRatioFromBeta, ppnBetaFromB2]
    norm_num

/-- **Relay Profile 2 (`(1 - 3u)^{1/3}`) Calculus & Komar--Gauss Violation (`tab:relay_uniqueness`)**:
For `u < 1/3`, `α₂'(u) = -(1 - 3u)^{-2/3}`, normalized Komar--Gauss flux equals `1 / α₂(u)`,
quadratic Taylor coefficient `b₂ = -1` gives `β_PPN = 1/2` and perihelion ratio `7/6`. -/
theorem hasDerivAt_relayProfile2_komar_flux {u : ℝ} (hu : u < 1 / 3) :
    HasDerivAt relayProfile2 (-(1 - 3 * u) ^ (-(2 : ℝ) / 3)) u ∧
      -relayProfile2 u * (-(1 - 3 * u) ^ (-(2 : ℝ) / 3)) = 1 / relayProfile2 u ∧
      (1 - u - u ^ 2) ^ 3 - (1 - 3 * u) = u ^ 3 * (5 - 3 * u ^ 2 - u ^ 3) ∧
      ppnBetaFromB2 (-1) = 1 / 2 ∧
      perihelionRatioFromBeta (ppnBetaFromB2 (-1)) = 7 / 6 := by
  have hpos : 0 < 1 - 3 * u := by linarith
  have h_lin : HasDerivAt (fun x => 1 - 3 * x) (-3) u := by
    have h : HasDerivAt (fun x => 1 - 3 * id x) (0 - 3 * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 3)
    exact h.congr_deriv (by ring)
  have h_rpow := h_lin.rpow_const (p := (1 : ℝ) / 3) (Or.inl hpos.ne')
  refine ⟨?_, ?_, by ring, ?_, ?_⟩
  · unfold relayProfile2
    refine h_rpow.congr_deriv ?_
    have hexp : (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 := by norm_num
    rw [hexp]
    ring
  · dsimp only [relayProfile2]
    have hmul : -((1 - 3 * u) ^ ((1 : ℝ) / 3)) * -((1 - 3 * u) ^ (-(2 : ℝ) / 3)) =
        (1 - 3 * u) ^ ((1 : ℝ) / 3) * (1 - 3 * u) ^ (-(2 : ℝ) / 3) := by ring
    rw [hmul, ← Real.rpow_add hpos]
    have hexp : (1 : ℝ) / 3 + -(2 : ℝ) / 3 = -((1 : ℝ) / 3) := by norm_num
    rw [hexp, Real.rpow_neg hpos.le, inv_eq_one_div]
  · dsimp only [ppnBetaFromB2]
    norm_num
  · dsimp only [perihelionRatioFromBeta, ppnBetaFromB2]
    norm_num

/-- **Relay Profile 3 (`1 - u`) Calculus & Komar--Gauss Violation (`tab:relay_uniqueness`)**:
`α₃'(u) = -1`, normalized Komar--Gauss flux equals `α₃(u)`, `b₂ = 0` gives `β_PPN = 3/2` and
perihelion ratio `5/6`. -/
theorem hasDerivAt_relayProfile3_komar_flux (u : ℝ) :
    HasDerivAt relayProfile3 (-1) u ∧
      -relayProfile3 u * (-1) = relayProfile3 u ∧
      ppnBetaFromB2 0 = 3 / 2 ∧
      perihelionRatioFromBeta (ppnBetaFromB2 0) = 5 / 6 := by
  refine ⟨?_, by ring, ?_, ?_⟩
  · unfold relayProfile3
    have h : HasDerivAt (fun x => 1 - id x) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    exact h.congr_deriv (by ring)
  · dsimp only [ppnBetaFromB2]
    norm_num
  · dsimp only [perihelionRatioFromBeta, ppnBetaFromB2]
    norm_num

/-- **Relay Profile 4 (`exp(-u)`) Calculus & Komar--Gauss Violation (`tab:relay_uniqueness`)**:
`α₄'(u) = -exp(-u)`, normalized Komar--Gauss flux equals `α₄(u)²`, `b₂ = 1/2` gives `β_PPN = 2`
and perihelion ratio `2/3`. -/
theorem hasDerivAt_relayProfile4_komar_flux (u : ℝ) :
    HasDerivAt relayProfile4 (-Real.exp (-u)) u ∧
      -relayProfile4 u * (-Real.exp (-u)) = (relayProfile4 u) ^ 2 ∧
      ppnBetaFromB2 (1 / 2) = 2 ∧
      perihelionRatioFromBeta (ppnBetaFromB2 (1 / 2)) = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold relayProfile4
    have h_neg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    exact h_neg.exp.congr_deriv (by ring)
  · dsimp only [relayProfile4]
    ring
  · dsimp only [ppnBetaFromB2]
    norm_num
  · dsimp only [perihelionRatioFromBeta, ppnBetaFromB2]
    norm_num

/-- **Komar--Gauss Flux Conservation Uniquely Selects `√(1 - 2u)` (`thm:cell_relay_uniqueness`(ii))**:
On every exterior shell `0 < u < 1/3`, Profile 1 has exact unit Komar--Gauss flux `1`, whereas
Profiles 2, 3, and 4 strictly violate unit flux (`1 / α₂(u) > 1`, `α₃(u) < 1`, `α₄(u)² < 1`). -/
theorem komar_gauss_uniquely_selects_profile1 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 3) :
    1 < 1 / relayProfile2 u ∧
      relayProfile3 u < 1 ∧
      (relayProfile4 u) ^ 2 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [relayProfile2]
    have hpos : 0 < 1 - 3 * u := by linarith
    have hlt1 : 1 - 3 * u < 1 := by linarith
    have hrpow_pos : 0 < (1 - 3 * u) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
    have hrpow_lt1 : (1 - 3 * u) ^ ((1 : ℝ) / 3) < 1 := by
      calc
        (1 - 3 * u) ^ ((1 : ℝ) / 3) < (1 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_lt_rpow hpos.le hlt1 (by norm_num)
        _ = 1 := Real.one_rpow _
    exact (one_lt_div hrpow_pos).mpr hrpow_lt1
  · dsimp only [relayProfile3]
    linarith
  · dsimp only [relayProfile4]
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hexp_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith only [hexp_pos, hexp_lt1]

/-! ### Part 4: Stretched-Horizon Quartic Equation & Exact Tolman Relation -/

/-- Stretched-horizon quartic polynomial `f(r) = r³ (r - 1)` (`eq:stretched_quartic`). -/
def stretchedQuartic (r : ℝ) : ℝ :=
  r ^ 3 * (r - 1)

/-- Hawking temperature `T_Haw = ℏ c / (4π k_B R_s)`. -/
noncomputable def hawkingTemp (ℏ c kB Rs : ℝ) : ℝ :=
  ℏ * c / (4 * Real.pi * kB * Rs)

/-- Local Tolman temperature `T_Tol = T_Haw / α`. -/
noncomputable def tolmanTemp (T_Haw alpha : ℝ) : ℝ :=
  T_Haw / alpha

/-- **Stretched-Horizon Quartic Derivative & Positivity (`thm:cell_relay_uniqueness`(iii))**:
`f'(r) = 4 r³ - 3 r² ≥ 1 > 0` for all `r ≥ 1`. -/
theorem hasDerivAt_stretchedQuartic_and_pos (r : ℝ) :
    HasDerivAt stretchedQuartic (4 * r ^ 3 - 3 * r ^ 2) r ∧
      (1 ≤ r → 1 ≤ 4 * r ^ 3 - 3 * r ^ 2) := by
  refine ⟨?_, ?_⟩
  · have h_eq : stretchedQuartic = fun x : ℝ => x ^ 4 - x ^ 3 := by
      funext x
      dsimp only [stretchedQuartic]
      ring
    rw [h_eq]
    have h_sub : HasDerivAt (fun x : ℝ => x ^ 4 - x ^ 3)
        ((4 : ℕ) * r ^ (4 - 1) - (3 : ℕ) * r ^ (3 - 1)) r :=
      (hasDerivAt_pow 4 r).sub (hasDerivAt_pow 3 r)
    exact h_sub.congr_deriv (by push_cast; ring)
  · intro hr
    have h_decomp : 4 * r ^ 3 - 3 * r ^ 2 - 1 = (r - 1) * (4 * r ^ 2 + r + 1) := by ring
    have hr1 : 0 ≤ r - 1 := by linarith
    have hr2 : 0 ≤ 4 * r ^ 2 + r + 1 := by positivity
    have hprod : 0 ≤ (r - 1) * (4 * r ^ 2 + r + 1) := mul_nonneg hr1 hr2
    linarith

/-- **Strict Monotonicity of `r³ (r - 1)` on `[1, ∞)` (`thm:cell_relay_uniqueness`(iii))**. -/
theorem strictMonoOn_stretchedQuartic : StrictMonoOn stretchedQuartic (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only [stretchedQuartic]
  have ha1 : (1 : ℝ) ≤ a := ha
  have hb1 : 1 < b := lt_of_le_of_lt ha1 hab
  have h_diff : b ^ 3 * (b - 1) - a ^ 3 * (a - 1) =
      (b - a) * (b ^ 2 * (b - 1) + b * a * (b - 1) + a ^ 2 * (b - 1) + a ^ 3) := by ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1.le
  have h_factor : 0 < b ^ 2 * (b - 1) + b * a * (b - 1) + a ^ 2 * (b - 1) + a ^ 3 := by
    positivity
  have h_prod : 0 < b ^ 3 * (b - 1) - a ^ 3 * (a - 1) := by
    rw [h_diff]
    exact mul_pos hba h_factor
  linarith

/-- **Stretched-Horizon Root Existence, Uniqueness & Exact Two-Sided Enclosure
(`thm:cell_relay_uniqueness`(iii), `eq:stretched_quartic`, `eq:stretched_enclosure`)**:
For every `lp_bar > 0`, `r³ (r - 1) = lp_bar²` has a unique solution `r_sat` in `[1, ∞)`, and that
unique root obeys `1 + lp_bar² / (1 + lp_bar²)³ < r_sat < 1 + lp_bar²`. -/
theorem stretched_horizon_root_exists_unique_and_enclosed {lp_bar : ℝ} (hlp : 0 < lp_bar) :
    ∃! r_sat : ℝ, 1 ≤ r_sat ∧ stretchedQuartic r_sat = lp_bar ^ 2 ∧
      1 + lp_bar ^ 2 / (1 + lp_bar ^ 2) ^ 3 < r_sat ∧ r_sat < 1 + lp_bar ^ 2 := by
  have hlp2 : 0 < lp_bar ^ 2 := sq_pos_of_pos hlp
  have h_cont : ContinuousOn stretchedQuartic (Set.Icc 1 (1 + lp_bar ^ 2)) := by
    unfold stretchedQuartic
    fun_prop
  have hf1 : stretchedQuartic 1 = 0 := by
    dsimp only [stretchedQuartic]
    norm_num
  have hf_hi : stretchedQuartic (1 + lp_bar ^ 2) = (1 + lp_bar ^ 2) ^ 3 * lp_bar ^ 2 := by
    dsimp only [stretchedQuartic]
    ring
  have h_cube_gt1 : 1 < (1 + lp_bar ^ 2) ^ 3 := by
    have h_exp : (1 + lp_bar ^ 2) ^ 3 - 1 = lp_bar ^ 2 * (3 + 3 * lp_bar ^ 2 + lp_bar ^ 4) := by
      ring
    have h_pos : 0 < lp_bar ^ 2 * (3 + 3 * lp_bar ^ 2 + lp_bar ^ 4) := by positivity
    linarith
  have h_target_lt_hi : lp_bar ^ 2 < stretchedQuartic (1 + lp_bar ^ 2) := by
    rw [hf_hi]
    nlinarith only [hlp2, h_cube_gt1]
  have h_mem : lp_bar ^ 2 ∈ Set.Icc (stretchedQuartic 1) (stretchedQuartic (1 + lp_bar ^ 2)) := by
    rw [hf1]
    exact ⟨hlp2.le, h_target_lt_hi.le⟩
  obtain ⟨r_sat, hr_icc, hr_eq⟩ :=
    intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + lp_bar ^ 2) h_cont h_mem
  have hr_ge1 : 1 ≤ r_sat := hr_icc.1
  have hr_lt_hi : r_sat < 1 + lp_bar ^ 2 := by
    rcases eq_or_lt_of_le hr_icc.2 with rfl | hlt
    · linarith [hr_eq, h_target_lt_hi]
    · exact hlt
  have hr_gt1 : 1 < r_sat := by
    rcases eq_or_lt_of_le hr_ge1 with rfl | hgt
    · linarith [hr_eq, hf1, hlp2]
    · exact hgt
  have hr_gt_lo : 1 + lp_bar ^ 2 / (1 + lp_bar ^ 2) ^ 3 < r_sat := by
    have hr_pos : 0 < r_sat := lt_trans zero_lt_one hr_gt1
    have hr_sub_pos : 0 < r_sat - 1 := sub_pos.mpr hr_gt1
    have hr_cube_lt : r_sat ^ 3 < (1 + lp_bar ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hr_lt_hi hr_pos.le (by decide)
    have h_prod_lt : lp_bar ^ 2 < (r_sat - 1) * (1 + lp_bar ^ 2) ^ 3 := by
      calc
        lp_bar ^ 2 = r_sat ^ 3 * (r_sat - 1) := hr_eq.symm
        _ = (r_sat - 1) * r_sat ^ 3 := by ring
        _ < (r_sat - 1) * (1 + lp_bar ^ 2) ^ 3 :=
          mul_lt_mul_of_pos_left hr_cube_lt hr_sub_pos
    have h_div_lt : lp_bar ^ 2 / (1 + lp_bar ^ 2) ^ 3 < r_sat - 1 :=
      (div_lt_iff₀ (by positivity)).mpr h_prod_lt
    linarith
  refine ⟨r_sat, ⟨hr_ge1, hr_eq, hr_gt_lo, hr_lt_hi⟩, ?_⟩
  intro y hy
  exact strictMonoOn_stretchedQuartic.injOn hy.1 hr_ge1 (hy.2.1.trans hr_eq.symm)

/-- **Stretched-Horizon Exact Tolman Temperature Relation (`eq:stretched_clearance_tolman`)**:
At the stretched-horizon root `r_sat > 1` satisfying `r_sat³ (r_sat - 1) = (ℓ_P / R_s)²`, the clock
factor obeys `α_sat = √(1 - 1 / r_sat) = (ℓ_P / R_s) / r_sat²` and the local Tolman temperature
satisfies `T_Tol(r_sat) = (T_P / (4π)) r_sat²` (equivalently `T_Tol(r_sat) / r_sat² = T_P / (4π)`)
identically for every black-hole mass. -/
theorem stretched_horizon_tolman_temperature_identity {ℏ G c kB Rs r_sat : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hRs : 0 < Rs)
    (hr : 1 < r_sat)
    (h_root : stretchedQuartic r_sat = (SGM.Fields.planckLength ℏ G c / Rs) ^ 2) :
    Real.sqrt (1 - 1 / r_sat) = (SGM.Fields.planckLength ℏ G c / Rs) / r_sat ^ 2 ∧
      tolmanTemp (hawkingTemp ℏ c kB Rs) (Real.sqrt (1 - 1 / r_sat)) =
        (planckTemp ℏ G c kB / (4 * Real.pi)) * r_sat ^ 2 ∧
      tolmanTemp (hawkingTemp ℏ c kB Rs) (Real.sqrt (1 - 1 / r_sat)) / r_sat ^ 2 =
        planckTemp ℏ G c kB / (4 * Real.pi) := by
  have hr_pos : 0 < r_sat := lt_trans zero_lt_one hr
  have hr0 : r_sat ≠ 0 := hr_pos.ne'
  have hlP_pos : 0 < SGM.Fields.planckLength ℏ G c := by
    dsimp only [SGM.Fields.planckLength]
    exact Real.sqrt_pos.mpr (by positivity)
  have h_alpha : Real.sqrt (1 - 1 / r_sat) = (SGM.Fields.planckLength ℏ G c / Rs) / r_sat ^ 2 := by
    have h_inside : 1 - 1 / r_sat = ((SGM.Fields.planckLength ℏ G c / Rs) / r_sat ^ 2) ^ 2 := by
      have h_q : r_sat ^ 3 * (r_sat - 1) = (SGM.Fields.planckLength ℏ G c / Rs) ^ 2 := h_root
      calc
        1 - 1 / r_sat = (r_sat ^ 3 * (r_sat - 1)) / r_sat ^ 4 := by field_simp
        _ = (SGM.Fields.planckLength ℏ G c / Rs) ^ 2 / r_sat ^ 4 := by rw [h_q]
        _ = ((SGM.Fields.planckLength ℏ G c / Rs) / r_sat ^ 2) ^ 2 := by ring
    rw [h_inside]
    exact Real.sqrt_sq (by positivity)
  have hlP_mP : SGM.Fields.planckLength ℏ G c * SGM.Fields.planckMass ℏ G c = ℏ / c := by
    have h_nn1 : 0 ≤ SGM.Fields.planckLength ℏ G c * SGM.Fields.planckMass ℏ G c := by
      dsimp only [SGM.Fields.planckLength, SGM.Fields.planckMass]
      positivity
    have h_nn2 : 0 ≤ ℏ / c := by positivity
    rw [← sq_eq_sq₀ h_nn1 h_nn2]
    dsimp only [SGM.Fields.planckLength, SGM.Fields.planckMass]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hG0 : G ≠ 0 := hG.ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
  have hRs0 : Rs ≠ 0 := hRs.ne'
  have hlP0 : SGM.Fields.planckLength ℏ G c ≠ 0 := hlP_pos.ne'
  have hkB0 : kB ≠ 0 := hkB.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_hc : ℏ * c = SGM.Fields.planckLength ℏ G c * SGM.Fields.planckMass ℏ G c * c ^ 2 := by
    rw [hlP_mP]
    field_simp
  have h_tol : tolmanTemp (hawkingTemp ℏ c kB Rs) (Real.sqrt (1 - 1 / r_sat)) =
      (planckTemp ℏ G c kB / (4 * Real.pi)) * r_sat ^ 2 := by
    rw [h_alpha]
    dsimp only [tolmanTemp, hawkingTemp, planckTemp, planckEnergy]
    rw [h_hc]
    field_simp
  refine ⟨h_alpha, h_tol, ?_⟩
  rw [h_tol]
  field_simp

/-- Exact Schwarzschild exterior proper radial distance from the horizon `r = R_s` to areal radius
`r > R_s` expressed via `α = √(1 - R_s/r)`: `ℓ_prop(α) = R_s [α/(1-α²) + (1/2) ln((1+α)/(1-α))]`
(using `artanh α = (1/2) ln((1+α)/(1-α))`). -/
noncomputable def properClearance (Rs a : ℝ) : ℝ :=
  Rs * (a / (1 - a ^ 2) + (1 / 2) * Real.log ((1 + a) / (1 - a)))

/-- **Genuine `HasDerivAt` Verification of the Stretched-Horizon Proper-Clearance Antiderivative
(`eq:stretched_clearance_tolman`)**:
For every `0 < R_s < r`, differentiating `r ↦ ℓ_prop(R_s, √(1 - R_s/r))` yields `1 / √(1 - R_s/r)`
identically, confirming `ℓ_prop(α) = ∫_{R_s}^r dr' / √(1 - R_s/r')`. -/
theorem hasDerivAt_stretched_horizon_proper_clearance {Rs r : ℝ} (hRs : 0 < Rs) (hr : Rs < r) :
    HasDerivAt (fun x => properClearance Rs (Real.sqrt (1 - Rs / x)))
      (1 / Real.sqrt (1 - Rs / r)) r := by
  have hr_pos : 0 < r := lt_trans hRs hr
  have hr0 : r ≠ 0 := hr_pos.ne'
  have h_sub_pos : 0 < 1 - Rs / r := by
    have hlt : Rs / r < 1 := (div_lt_one hr_pos).mpr hr
    linarith
  have h_a_pos : 0 < Real.sqrt (1 - Rs / r) := Real.sqrt_pos.mpr h_sub_pos
  have h_a_sq : (Real.sqrt (1 - Rs / r)) ^ 2 = 1 - Rs / r := Real.sq_sqrt h_sub_pos.le
  have h_a_lt_one : Real.sqrt (1 - Rs / r) < 1 := by
    have h1 : (Real.sqrt (1 - Rs / r)) ^ 2 < 1 ^ 2 := by
      rw [h_a_sq]
      have : 0 < Rs / r := div_pos hRs hr_pos
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
  set a := Real.sqrt (1 - Rs / r)
  have h1ma_pos : 0 < 1 - a := by linarith
  have h1pa_pos : 0 < 1 + a := by linarith
  have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have h1ma2_ne : 1 - a ^ 2 ≠ 0 := h1ma2_pos.ne'
  have h1ma_ne : 1 - a ≠ 0 := h1ma_pos.ne'
  have h1pa_ne : 1 + a ≠ 0 := h1pa_pos.ne'
  -- Step 1: d/da [properClearance Rs a] = 2 Rs / (1 - a^2)^2
  have hd_t1 : HasDerivAt (fun u : ℝ => u / (1 - u ^ 2))
      ((1 * (1 - a ^ 2) - a * (-(2 * a))) / (1 - a ^ 2) ^ 2) a := by
    have hden : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (0 - 2 * a ^ 1) a :=
      (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a)
    have hden' : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * a)) a := by
      convert hden using 1; ring
    exact (hasDerivAt_id a).div hden' h1ma2_ne
  have hd_q : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
      ((1 * (1 - a) - (1 + a) * (-1)) / (1 - a) ^ 2) a := by
    have hnum : HasDerivAt (fun u : ℝ => 1 + u) (0 + 1) a :=
      (hasDerivAt_const a (1 : ℝ)).add (hasDerivAt_id a)
    have hden : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) a :=
      (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)
    convert hnum.div hden h1ma_ne using 1; ring
  have hq_ne : (1 + a) / (1 - a) ≠ 0 := (div_pos h1pa_pos h1ma_pos).ne'
  have hd_log : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)))
      (((1 * (1 - a) - (1 + a) * (-1)) / (1 - a) ^ 2) / ((1 + a) / (1 - a))) a :=
    hd_q.log hq_ne
  have hd_prop : HasDerivAt (fun u : ℝ => properClearance Rs u)
      (2 * Rs / (1 - a ^ 2) ^ 2) a := by
    have hcomb := (hd_t1.add (hd_log.const_mul (1 / 2 : ℝ))).const_mul Rs
    have hfun : (fun u : ℝ => properClearance Rs u) =
        (fun u : ℝ => Rs * (u / (1 - u ^ 2) + (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)))) := by
      funext u
      rfl
    rw [hfun]
    refine hcomb.congr_deriv ?_
    field_simp
    ring
  -- Step 2: d/dr [√(1 - Rs/r)] = (Rs / r^2) / (2 a)
  have hd_inner : HasDerivAt (fun x : ℝ => 1 - Rs / x) (Rs / r ^ 2) r := by
    have hdiv : HasDerivAt (fun x : ℝ => Rs / x) (-(Rs / r ^ 2)) r := by
      refine ((hasDerivAt_const r Rs).div (hasDerivAt_id r) hr0).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine ((hasDerivAt_const r (1 : ℝ)).sub hdiv).congr_deriv ?_
    ring
  have hd_a : HasDerivAt (fun x : ℝ => Real.sqrt (1 - Rs / x)) ((Rs / r ^ 2) / (2 * a)) r := by
    refine (hd_inner.sqrt h_sub_pos.ne').congr_deriv ?_
    ring
  -- Step 3: Chain rule
  have h_chain : HasDerivAt ((fun u => properClearance Rs u) ∘ (fun x => Real.sqrt (1 - Rs / x)))
      (2 * Rs / (1 - a ^ 2) ^ 2 * (Rs / r ^ 2 / (2 * a))) r :=
    hd_prop.comp r hd_a
  have h_chain' : HasDerivAt (fun x => properClearance Rs (Real.sqrt (1 - Rs / x)))
      (2 * Rs / (1 - a ^ 2) ^ 2 * (Rs / r ^ 2 / (2 * a))) r := h_chain
  refine h_chain'.congr_deriv ?_
  have ha0 : a ≠ 0 := h_a_pos.ne'
  have h1ma2_eq : 1 - a ^ 2 = Rs / r := by
    rw [h_a_sq]
    ring
  rw [h1ma2_eq]
  have hRs0 : Rs ≠ 0 := hRs.ne'
  field_simp

/-- **Canonical Uncertainty Invariance vs.\ Mixed-Frame Gravitational Redshift Bound**
(`prop:mixed_frame_uncertainty`, Eqs.~\eqref{eq:canonical_uncertainty_invariance}--
\eqref{eq:mixed_frame_uncertainty}):
For constant local lapse `α > 0` across a narrow wavepacket with local uncertainty bounds
`Δx_loc · Δp_loc ≥ ℏ/2` and `Δτ · ΔE_loc ≥ ℏ/2`:
1. Same-chart canonical pairs cancel `α` identically:
   `Δr · Δp_r = Δx_loc · Δp_loc ≥ ℏ/2` and `Δt · ΔE_∞ = Δτ · ΔE_loc ≥ ℏ/2`.
2. Mixed-frame pairing introduces one exact factor of `α`:
   `Δr · Δp_loc ≥ (ℏ/2) α`, `Δτ · ΔE_∞ ≥ (ℏ/2) α`, and `Δx_loc · Δp_∞ ≥ (ℏ/2) α`.
3. Weak-field linearization `1 - w` strictly overshoots `√(1 - 2w)` for all `w ∈ (0, 1/2]`. -/
theorem canonical_uncertainty_invariance_and_mixed_frame_bound
    {ℏ α Δx_loc Δp_loc Δτ ΔE_loc : ℝ}
    (hα : 0 < α)
    (h_xp : ℏ / 2 ≤ Δx_loc * Δp_loc)
    (h_Et : ℏ / 2 ≤ Δτ * ΔE_loc) :
    let Δr := α * Δx_loc
    let Δp_r := Δp_loc / α
    let Δt := Δτ / α
    let ΔE_inf := α * ΔE_loc
    let Δp_inf := α * Δp_loc
    (Δr * Δp_r = Δx_loc * Δp_loc ∧ ℏ / 2 ≤ Δr * Δp_r) ∧
      (Δt * ΔE_inf = Δτ * ΔE_loc ∧ ℏ / 2 ≤ Δt * ΔE_inf) ∧
      ((ℏ / 2) * α ≤ Δr * Δp_loc ∧
        (ℏ / 2) * α ≤ Δτ * ΔE_inf ∧
        (ℏ / 2) * α ≤ Δx_loc * Δp_inf) ∧
      (∀ w : ℝ, 0 < w → w ≤ 1 / 2 → Real.sqrt (1 - 2 * w) < 1 - w) := by
  dsimp only
  have hα0 : α ≠ 0 := hα.ne'
  have h1 : (α * Δx_loc) * (Δp_loc / α) = Δx_loc * Δp_loc := by field_simp
  have h2 : (Δτ / α) * (α * ΔE_loc) = Δτ * ΔE_loc := by field_simp
  refine ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · intro w hw0 hw1
    have h1mw_pos : 0 < 1 - w := by linarith
    have h1m2w_nn : 0 ≤ 1 - 2 * w := by linarith
    have hsq : (Real.sqrt (1 - 2 * w)) ^ 2 < (1 - w) ^ 2 := by
      rw [Real.sq_sqrt h1m2w_nn]
      nlinarith
    nlinarith [Real.sqrt_nonneg (1 - 2 * w)]

end SGM.Horizons

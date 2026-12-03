import SGM.Horizons.HorizonThermodynamics

/-!
# Weyl-Frame Flat-Space Cosmology, Radiative Entropy-Export Ceilings & Operational Boundaries
(`papers/sgm_horizons.tex` — `thm:weyl_flat_cosmology`,
`thm:unitarity_sbni_redshift`, `thm:radiative_export_bottleneck`,
`prop:graviton_mode_exclusion`, `thm:retarded_and_lifting_dichotomy`)

Formalizes Sections V and VI of `papers/sgm_horizons.tex`:
1. **All-Orders Weyl-Frame Flat-Space Cosmological Kinematics (`thm:weyl_flat_cosmology`,
   `eq:weyl_observables`, `eq:weyl_q_derivation`, `eq:propagation_deceleration`)**:
   - Genuine `HasDerivAt` proofs of `H = τ'' / (τ')²`, proper-time derivative `dH/dτ`, and
     deceleration parameter `q = -1 - (dH/dτ) / H² = 1 - τ''' τ' / (τ'')²`.
   - Exact de Sitter (`τ'(t) = 1 / (H₀ (t_s - t)) ⟹ H = H₀, q = -1`), coasting
     (`τ'(t) = exp(H₀ t) ⟹ q = 0`), and radiation (`τ'(t) = a₁ t ⟹ q = 1`) kinematics.
   - Propagation-deceleration gauge `dc/dτ = -c H` and `dc/dr = -H`, Unruh--Davies recovery
     `T_U(c₀ H₀) = T_GH`, Etherington distance duality `D_L = (1 + z)² D_A`, and exact `HasDerivAt`
     isentropic photon-gas redshift `d/dt [(4/3) a_rad (T₀ / τ')³ (V₀ (τ')³)] = 0`.
2. **Continuum Radiative Entropy-Export Ceilings & Asymptotic Reversibility**:
   - Energy-budgeted (`N_er_E`) and power-budgeted (`N_er_P`) Stefan--Boltzmann radiative bit-export
     ceilings and exact `(3/4)^{1/4}` ratio to `N_CKN` at `T_tilde = R_tilde` and `α_lum = 1/2`.
   - Strong-field Schwarzschild photon-sphere lensing area ratio `A_capt,eff / A_hor = 27/4`,
     boosting radiative export by `(27/4)^{1/4}` and combining with `(3/4)^{1/4}` to `3/2`.
   - Asymptotic reversibility bound `η_er(R_tilde) ∝ R_tilde^{-1/2} → 0` as `R_tilde → ∞`.
3. **Reeb--Wolf Decoherence vs. Erasure Split, Huygens Flux Conservation & Local CHSH Bound**:
   - Reeb--Wolf non-negativity `ΔS_A + Q_B / (k_B T) = I(A':B') + D(ρ_B' ‖ ρ_B) ≥ 0`, separating
     dissipationless pure decoherence (`ΔS_A ≥ 0`, `Q_B = 0` permitted) from state reset / erasure
     (`Q_B ≥ k_B T (-ΔS_A) > 0` for `ΔS_A < 0`).
   - Exact Huygens spherical-shell flux conservation `4π r² ‖(r₀ / r) • χ‖² = 4π r₀² ‖χ‖²` on any
     normed `ℝ`-module (and `Complex.normSq` on `ℂ`).
   - Exact deterministic local CHSH algebraic identity `(a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁)² = 4` on
     `{-1, 1}⁴` and `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2` on `[-1, 1]⁴` versus `2 < 2 √2`.
-/

namespace SGM.Horizons

/-! ### Part 1: All-Orders Weyl-Frame Flat-Space Cosmological Kinematics -/

/-- Weyl-frame Hubble rate `H = τ'' / (τ')²` (`eq:weyl_observables`). -/
noncomputable def weylHubble (tp tpp : ℝ) : ℝ :=
  tpp / tp ^ 2

/-- Weyl-frame deceleration parameter `q = 1 - τ''' τ' / (τ'')²` (`eq:weyl_observables`). -/
noncomputable def weylDeceleration (tp tpp tppp : ℝ) : ℝ :=
  1 - tppp * tp / tpp ^ 2

/-- Effective coordinate light speed referred to atomic proper time `c(τ) = c₀ / τ'`
(`eq:propagation_deceleration`). -/
noncomputable def weylCoordLightSpeed (c0 tp : ℝ) : ℝ :=
  c0 / tp

/-- **Weyl-Frame Hubble Derivative & Deceleration Parameter (`thm:weyl_flat_cosmology`(i),
`eq:weyl_observables`, `eq:weyl_q_derivation`)**:
For any smooth clock-rate factor `τ'(t) = tp_fn t ≠ 0` with `τ''(t) = tpp_fn t ≠ 0` and
`τ'''(t) = tppp`, `H(t) = τ''(t) / τ'(t)²` has conformal derivative
`dH/dt = (τ''' τ' - 2 (τ'')²) / (τ')³`, and `-1 - (dH/dτ) / H² = 1 - τ''' τ' / (τ'')²`. -/
theorem hasDerivAt_weylHubble_and_deceleration {tp_fn tpp_fn : ℝ → ℝ} {t tppp : ℝ}
    (htp0 : tp_fn t ≠ 0) (htpp0 : tpp_fn t ≠ 0)
    (hd1 : HasDerivAt tp_fn (tpp_fn t) t)
    (hd2 : HasDerivAt tpp_fn tppp t) :
    HasDerivAt (fun s => weylHubble (tp_fn s) (tpp_fn s))
        ((tppp * tp_fn t - 2 * (tpp_fn t) ^ 2) / (tp_fn t) ^ 3) t ∧
      -1 - ((1 / tp_fn t) * ((tppp * tp_fn t - 2 * (tpp_fn t) ^ 2) / (tp_fn t) ^ 3)) /
          (weylHubble (tp_fn t) (tpp_fn t)) ^ 2 =
        weylDeceleration (tp_fn t) (tpp_fn t) tppp := by
  have h_sq : HasDerivAt (fun s => (tp_fn s) ^ 2) (2 * tp_fn t * tpp_fn t) t :=
    (hd1.pow 2).congr_deriv (by push_cast; ring)
  have h_quot : HasDerivAt (fun s => tpp_fn s / (tp_fn s) ^ 2)
      ((tppp * (tp_fn t) ^ 2 - tpp_fn t * (2 * tp_fn t * tpp_fn t)) / ((tp_fn t) ^ 2) ^ 2) t :=
    hd2.div h_sq (pow_ne_zero 2 htp0)
  refine ⟨?_, ?_⟩
  · unfold weylHubble
    exact h_quot.congr_deriv (by field_simp)
  · dsimp only [weylHubble, weylDeceleration]
    field_simp
    ring

/-- De Sitter conformal clock-rate profile `τ'_dS(t) = 1 / (H₀ (t_s - t))`. -/
noncomputable def weylDeSitterClock (H0 ts t : ℝ) : ℝ :=
  1 / (H0 * (ts - t))

/-- **De Sitter Weyl-Frame Kinematics (`thm:weyl_flat_cosmology`(i))**:
`τ'_dS(t) = 1 / (H₀ (t_s - t))` satisfies `H = H₀` and `q = -1` identically. -/
theorem weyl_deSitter_kinematics {H0 ts t : ℝ} (hH0 : H0 ≠ 0) (ht : t ≠ ts) :
    HasDerivAt (weylDeSitterClock H0 ts) (1 / (H0 * (ts - t) ^ 2)) t ∧
      HasDerivAt (fun s => 1 / (H0 * (ts - s) ^ 2)) (2 / (H0 * (ts - t) ^ 3)) t ∧
      weylHubble (weylDeSitterClock H0 ts t) (1 / (H0 * (ts - t) ^ 2)) = H0 ∧
      weylDeceleration (weylDeSitterClock H0 ts t)
        (1 / (H0 * (ts - t) ^ 2)) (2 / (H0 * (ts - t) ^ 3)) = -1 := by
  have hsub0 : ts - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have h_lin : HasDerivAt (fun s => ts - s) (-1) t := by
    have h : HasDerivAt (fun s => ts - id s) (0 - 1) t :=
      (hasDerivAt_const t ts).sub (hasDerivAt_id t)
    exact h.congr_deriv (by ring)
  have h_den1 : HasDerivAt (fun s => H0 * (ts - s)) (-H0) t :=
    (h_lin.const_mul H0).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s => 1 / (H0 * (ts - s)))
      ((0 * (H0 * (ts - t)) - 1 * (-H0)) / (H0 * (ts - t)) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div h_den1 (mul_ne_zero hH0 hsub0)
  have h_den2 : HasDerivAt (fun s => H0 * (ts - s) ^ 2) (-2 * H0 * (ts - t)) t :=
    ((h_lin.pow 2).const_mul H0).congr_deriv (by push_cast; ring)
  have hd2 : HasDerivAt (fun s => 1 / (H0 * (ts - s) ^ 2))
      ((0 * (H0 * (ts - t) ^ 2) - 1 * (-2 * H0 * (ts - t))) / (H0 * (ts - t) ^ 2) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div h_den2 (mul_ne_zero hH0 (pow_ne_zero 2 hsub0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylDeSitterClock
    exact hd1.congr_deriv (by field_simp; ring)
  · exact hd2.congr_deriv (by field_simp; ring)
  · dsimp only [weylHubble, weylDeSitterClock]
    field_simp
  · dsimp only [weylDeceleration, weylDeSitterClock]
    field_simp
    ring

/-- **Coasting (`q = 0`) & Radiation (`q = 1`) Weyl-Frame Kinematics (`thm:weyl_flat_cosmology`(i))**:
1. Conformal coasting profile `τ'(t) = exp(H₀ t)` (`a(τ) ∝ τ`) has `q = 0`.
2. Conformal linear profile `τ'(t) = a₁ t` (`a(τ) ∝ √τ`, radiation era) has `q = 1`, whereas a
   proper-time linear scale factor `a(τ) = a₁ τ` (`ä = 0`) has `-ä a / ȧ² = 0`. -/
theorem weyl_coasting_and_radiation_kinematics {H0 a1 : ℝ} (t : ℝ)
    (hH0 : H0 ≠ 0) (ha1 : a1 ≠ 0) :
    HasDerivAt (fun s => Real.exp (H0 * s)) (H0 * Real.exp (H0 * t)) t ∧
      HasDerivAt (fun s => H0 * Real.exp (H0 * s)) (H0 ^ 2 * Real.exp (H0 * t)) t ∧
      weylDeceleration (Real.exp (H0 * t))
        (H0 * Real.exp (H0 * t)) (H0 ^ 2 * Real.exp (H0 * t)) = 0 ∧
      weylDeceleration (a1 * t) a1 0 = 1 ∧
      -(0 * (a1 * t)) / a1 ^ 2 = 0 := by
  have hexp0 : Real.exp (H0 * t) ≠ 0 := (Real.exp_pos (H0 * t)).ne'
  have h_arg : HasDerivAt (fun s => H0 * s) H0 t := by
    have h : HasDerivAt (fun s => H0 * id s) (H0 * 1) t := (hasDerivAt_id t).const_mul H0
    exact h.congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s => Real.exp (H0 * s)) (H0 * Real.exp (H0 * t)) t :=
    h_arg.exp.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s => H0 * Real.exp (H0 * s)) (H0 ^ 2 * Real.exp (H0 * t)) t :=
    (hd1.const_mul H0).congr_deriv (by ring)
  refine ⟨hd1, hd2, ?_, ?_, by ring⟩
  · dsimp only [weylDeceleration]
    field_simp
    ring
  · dsimp only [weylDeceleration]
    field_simp
    ring

/-- **Propagation-Deceleration Gauge & Unruh--Davies Recovery of `T_GH`
(`thm:weyl_flat_cosmology`(iii), `eq:propagation_deceleration`)**:
For `c(τ) = c₀ / τ'(t)`, `dc/dτ = -c(τ) H`, spatial gradient `dc/dr = (1/c(τ)) dc/dτ = -H`, and
Unruh temperature at `a_eff = c₀ H₀` equals `T_GH = ℏ H₀ / (2π k_B)`. -/
theorem weyl_propagation_deceleration_and_unruh_gh {tp_fn : ℝ → ℝ} {c0 t tpp ℏ kB H0 : ℝ}
    (hc0 : c0 ≠ 0) (htp0 : tp_fn t ≠ 0) (hkB : kB ≠ 0)
    (hd1 : HasDerivAt tp_fn tpp t) :
    HasDerivAt (fun s => weylCoordLightSpeed c0 (tp_fn s)) (-c0 * tpp / (tp_fn t) ^ 2) t ∧
      (1 / tp_fn t) * (-c0 * tpp / (tp_fn t) ^ 2) =
        -weylCoordLightSpeed c0 (tp_fn t) * weylHubble (tp_fn t) tpp ∧
      (1 / weylCoordLightSpeed c0 (tp_fn t)) *
          ((1 / tp_fn t) * (-c0 * tpp / (tp_fn t) ^ 2)) =
        -weylHubble (tp_fn t) tpp ∧
      unruhTemp ℏ c0 kB (c0 * H0) = gibbonsHawkingTemp ℏ kB H0 := by
  have hd_c : HasDerivAt (fun s => c0 / tp_fn s)
      ((0 * tp_fn t - c0 * tpp) / (tp_fn t) ^ 2) t :=
    (hasDerivAt_const t c0).div hd1 htp0
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylCoordLightSpeed
    exact hd_c.congr_deriv (by ring)
  · dsimp only [weylCoordLightSpeed, weylHubble]
    field_simp
  · dsimp only [weylCoordLightSpeed, weylHubble]
    field_simp
  · dsimp only [unruhTemp, gibbonsHawkingTemp]
    field_simp

/-- **Exact Isentropic Photon-Gas Redshift & Etherington Distance Duality
(`thm:weyl_flat_cosmology`(i))**:
1. Comoving radiation entropy `S_γ(t) = (4/3) a_rad (T₀ / τ'(t))³ (V₀ τ'(t)³)` has exact derivative
   `0` at every epoch `t` with `τ'(t) ≠ 0`.
2. With `D_A = D_C / (1 + z)` and `D_L = (1 + z) D_C` (`1 + z ≠ 0`), `D_L = (1 + z)² D_A`. -/
theorem hasDerivAt_weyl_isentropic_and_etherington {tp_fn : ℝ → ℝ}
    {t tpp a_rad T0 V0 z D_C : ℝ}
    (htp0 : tp_fn t ≠ 0) (hz : 1 + z ≠ 0)
    (hd1 : HasDerivAt tp_fn tpp t) :
    HasDerivAt (fun s => (4 / 3) * a_rad * (T0 / tp_fn s) ^ 3 * (V0 * (tp_fn s) ^ 3)) 0 t ∧
      (1 + z) * D_C = (1 + z) ^ 2 * (D_C / (1 + z)) := by
  have h_T : HasDerivAt (fun s => T0 / tp_fn s) (-T0 * tpp / (tp_fn t) ^ 2) t := by
    have hq : HasDerivAt (fun s => T0 / tp_fn s)
        ((0 * tp_fn t - T0 * tpp) / (tp_fn t) ^ 2) t :=
      (hasDerivAt_const t T0).div hd1 htp0
    exact hq.congr_deriv (by ring)
  have h_T3 := (h_T.pow 3).const_mul ((4 / 3) * a_rad)
  have h_V3 := (hd1.pow 3).const_mul V0
  have h_prod : HasDerivAt
      (fun s => (4 / 3) * a_rad * (T0 / tp_fn s) ^ 3 * (V0 * (tp_fn s) ^ 3)) _ t :=
    h_T3.mul h_V3
  refine ⟨?_, ?_⟩
  · exact h_prod.congr_deriv (by simp only [Pi.pow_apply]; push_cast; field_simp; ring)
  · field_simp

/-! ### Part 2: Continuum Radiative Entropy-Export Ceilings & Asymptotic Reversibility -/

/-- Energy-budgeted Stefan--Boltzmann radiative bit-export ceiling `N_er(E_BH)` over Planck-scaled
radius `Rtil = R / ℓ_P` and duration `Ttil = T / t_P`. -/
noncomputable def radErasureCeilingEnergy (g_s Rtil Ttil : ℝ) : ℝ :=
  (4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 240) ^ ((1 : ℝ) / 4) *
    Rtil ^ ((5 : ℝ) / 4) * Ttil ^ ((1 : ℝ) / 4)

/-- Power-budgeted (`P = a_lum L_P`) Stefan--Boltzmann radiative bit-export ceiling `N_er(P)`. -/
noncomputable def radErasureCeilingPower (g_s a_lum Rtil Ttil : ℝ) : ℝ :=
  (4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) *
    a_lum ^ ((3 : ℝ) / 4) * Rtil ^ ((1 : ℝ) / 2) * Ttil

/-- Non-collapsed CKN relativistic thermal capacity in bits `N_CKN = S_rad^max / (k_B ln 2)`. -/
noncomputable def cknBitCeiling (g_s Rtil : ℝ) : ℝ :=
  (2 / (3 * Real.log 2)) * (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) *
    Rtil ^ ((3 : ℝ) / 2)

/-- Maximum irreversible fraction of Margolus--Levitin operations per crossing under continuous
radiative cooling `η_er(Rtil) ∝ Rtil^{-1/2}`. -/
noncomputable def maxIrreversibleBitFraction (g_s a_lum Rtil : ℝ) : ℝ :=
  (4 * Real.pi / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) *
    a_lum ^ ((3 : ℝ) / 4) * Rtil ^ (-(1 : ℝ) / 2)

/-- **Exact `(3/4)^{1/4}` Crossing-Time Ratio of Radiative Export to CKN Capacity**:
At one light-crossing time (`Ttil = Rtil`) and Dyson--Gibbons half-Planck luminosity
(`a_lum = 1/2`), both `N_er_E / N_CKN` and `N_er_P / N_CKN` equal `(3/4)^{1/4} < 1` identically. -/
theorem rad_erasure_to_ckn_three_quarters_rpow {g_s Rtil : ℝ}
    (hgs : 0 < g_s) (hR : 0 < Rtil) :
    radErasureCeilingEnergy g_s Rtil Rtil / cknBitCeiling g_s Rtil =
        ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) ∧
      radErasureCeilingPower g_s (1 / 2) Rtil Rtil / cknBitCeiling g_s Rtil =
        ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) ∧
      ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi_pos.ne'
  have hgs0 : g_s ≠ 0 := hgs.ne'
  have hR32_pos : 0 < Rtil ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hR _
  have hR32_ne : Rtil ^ ((3 : ℝ) / 2) ≠ 0 := hR32_pos.ne'
  have h_two_rpow : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h_den_pos : 0 < (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h_den_ne : (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) ≠ 0 := h_den_pos.ne'
  have h1 : radErasureCeilingEnergy g_s Rtil Rtil / cknBitCeiling g_s Rtil =
      ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) := by
    dsimp only [radErasureCeilingEnergy, cknBitCeiling]
    have hR_merge : Rtil ^ ((5 : ℝ) / 4) * Rtil ^ ((1 : ℝ) / 4) = Rtil ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hR]
      norm_num
    rw [ mul_assoc ((4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 240) ^ ((1 : ℝ) / 4)),
      hR_merge ]
    have h_alg :
        (4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 240) ^ ((1 : ℝ) / 4) *
            Rtil ^ ((3 : ℝ) / 2) /
          ((2 / (3 * Real.log 2)) * (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) *
            Rtil ^ ((3 : ℝ) / 2)) =
          2 * (Real.pi ^ 3 * g_s / 240) ^ ((1 : ℝ) / 4) /
            (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) := by
      field_simp
      ring
    rw [h_alg, h_two_rpow, ← Real.mul_rpow (by norm_num) (by positivity),
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h2 : radErasureCeilingPower g_s (1 / 2) Rtil Rtil / cknBitCeiling g_s Rtil =
      ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) := by
    dsimp only [radErasureCeilingPower, cknBitCeiling]
    have hR_merge : Rtil ^ ((1 : ℝ) / 2) * Rtil = Rtil ^ ((3 : ℝ) / 2) := by
      calc
        Rtil ^ ((1 : ℝ) / 2) * Rtil = Rtil ^ ((1 : ℝ) / 2) * Rtil ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = Rtil ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hR]
          norm_num
    have h_half : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 4) = ((1 : ℝ) / 8) ^ ((1 : ℝ) / 4) := by
      have h8 : ((1 : ℝ) / 8) = ((1 : ℝ) / 2) ^ (3 : ℕ) := by norm_num
      rw [h8, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [ mul_assoc ((4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) *
      ((1 : ℝ) / 2) ^ ((3 : ℝ) / 4)), hR_merge, h_half ]
    have h_alg :
        (4 / (3 * Real.log 2)) * (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) *
            ((1 : ℝ) / 8) ^ ((1 : ℝ) / 4) * Rtil ^ ((3 : ℝ) / 2) /
          ((2 / (3 * Real.log 2)) * (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) *
            Rtil ^ ((3 : ℝ) / 2)) =
          2 * (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) * ((1 : ℝ) / 8) ^ ((1 : ℝ) / 4) /
            (4 * Real.pi ^ 3 * g_s / 45) ^ ((1 : ℝ) / 4) := by
      field_simp
      ring
    rw [h_alg, h_two_rpow, ← Real.mul_rpow (by norm_num) (by positivity),
      ← Real.mul_rpow (by positivity) (by norm_num),
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h3 : ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) < 1 := by
    calc
      ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) < (1 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.one_rpow _
  exact ⟨h1, h2, h3⟩

/-- Piecewise geometrical-optics exterior Schwarzschild radiative area lensing factor
`A_{eff,∞}(R) / (4π R²)` for `R > R_s`: `(1 - R_s/R)^{-1}` on `R ≥ (3/2) R_s` and
`(27/4) (R_s/R)²` on `R_s < R < (3/2) R_s`. -/
noncomputable def schwarzschildLensingFactor (Rs R : ℝ) : ℝ :=
  if (3 / 2 : ℝ) * Rs ≤ R then (1 - Rs / R)⁻¹ else (27 / 4 : ℝ) * (Rs / R) ^ 2

/-- **Piecewise Exterior Schwarzschild Radiative Lensing & Photon-Sphere `(27/4)^{1/4}` Ceiling
(`thm:radiative_export_bottleneck`(i))**:
1. At the horizon `R_s = 2 r_g`, `A_capt,eff / A_hor = 27/4`, enhancing `A^{1/4}` entropy export
   by `(27/4)^{1/4}` and combining with `(3/4)^{1/4}` into `3/2`.
2. Across every exterior radius `R > R_s`, `schwarzschildLensingFactor R_s R` is continuous at the
   photon sphere `R = (3/2) R_s` (both branches equal `3`), strictly exceeds `1`, and is strictly
   bounded above by `27/4` (so its fourth root lies strictly in `(1, (27/4)^{1/4})`). -/
theorem photon_sphere_strong_field_radiative_factor {rg : ℝ} (hrg : 0 < rg) :
    let Rs := 2 * rg
    let b_crit := 3 * Real.sqrt 3 * rg
    let A_hor := 4 * Real.pi * Rs ^ 2
    let A_capt_eff := 4 * (Real.pi * b_crit ^ 2)
    A_capt_eff / A_hor = 27 / 4 ∧
      (A_capt_eff / A_hor) ^ ((1 : ℝ) / 4) = ((27 : ℝ) / 4) ^ ((1 : ℝ) / 4) ∧
      ((3 : ℝ) / 4) ^ ((1 : ℝ) / 4) * ((27 : ℝ) / 4) ^ ((1 : ℝ) / 4) = 3 / 2 ∧
      (schwarzschildLensingFactor Rs ((3 / 2) * Rs) = 3 ∧
        (27 / 4 : ℝ) * (Rs / ((3 / 2) * Rs)) ^ 2 = 3) ∧
      (∀ R : ℝ, Rs < R →
        1 < schwarzschildLensingFactor Rs R ∧ schwarzschildLensingFactor Rs R < 27 / 4) := by
  intro Rs b_crit A_hor A_capt_eff
  have hRs_pos : 0 < Rs := by dsimp only [Rs]; linarith
  have hRs0 : Rs ≠ 0 := hRs_pos.ne'
  have hrg0 : rg ≠ 0 := hrg.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_ratio : A_capt_eff / A_hor = 27 / 4 := by
    dsimp only [A_capt_eff, A_hor, b_crit, Rs]
    have hb2 : (3 * Real.sqrt 3 * rg) ^ 2 = 27 * rg ^ 2 := by
      calc
        (3 * Real.sqrt 3 * rg) ^ 2 = 9 * (Real.sqrt 3) ^ 2 * rg ^ 2 := by ring
        _ = 27 * rg ^ 2 := by rw [hsq3]; ring
    rw [hb2]
    field_simp
    ring
  refine ⟨h_ratio, by rw [h_ratio], ?_, ?_, ?_⟩
  · rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    have h81 : ((3 : ℝ) / 4) * (27 / 4) = ((3 : ℝ) / 2) ^ (4 : ℕ) := by norm_num
    rw [h81, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  · constructor
    · dsimp only [schwarzschildLensingFactor]
      simp only [le_rfl, ↓reduceIte]
      field_simp
      ring
    · field_simp
      ring
  · intro R hR
    have hR_pos : 0 < R := lt_trans hRs_pos hR
    dsimp only [schwarzschildLensingFactor]
    split_ifs with hge
    · have h1m_pos : 0 < 1 - Rs / R := by
        have hlt : Rs / R < 1 := (div_lt_one hR_pos).mpr hR
        linarith
      have h1m_lt1 : 1 - Rs / R < 1 := by
        have hpos : 0 < Rs / R := div_pos hRs_pos hR_pos
        linarith
      have h1m_ge : (1 / 3 : ℝ) ≤ 1 - Rs / R := by
        have hle : Rs / R ≤ 2 / 3 := by
          rw [div_le_iff₀ hR_pos]
          linarith
        linarith
      constructor
      · exact one_lt_inv_iff₀.mpr ⟨h1m_pos, h1m_lt1⟩
      · have hle3 : (1 - Rs / R)⁻¹ ≤ 3 := by
          rw [inv_le_comm₀ h1m_pos (by norm_num)]
          linarith
        linarith
    · push Not at hge
      have hq_lt1 : Rs / R < 1 := (div_lt_one hR_pos).mpr hR
      have hq_gt : 2 / 3 < Rs / R := by
        rw [lt_div_iff₀ hR_pos]
        linarith
      have hq_pos : 0 < Rs / R := div_pos hRs_pos hR_pos
      constructor
      · nlinarith
      · nlinarith

/-- **Asymptotic Reversibility Bound (`η_er(Rtil) ∝ Rtil^{-1/2} → 0`)**:
1. Dividing `N_er(P)` by the Margolus--Levitin operation ceiling `(Rtil / π) Ttil` cancels `Ttil`
   and yields `maxIrreversibleBitFraction g_s a_lum Rtil ∝ Rtil^{-1/2}`.
2. For every `ε > 0`, every macroscopic region above `(C / ε)²` Planck radii satisfies
   `maxIrreversibleBitFraction g_s a_lum Rtil < ε`. -/
theorem asymptotic_reversibility_bound {g_s a_lum Rtil Ttil ε : ℝ}
    (hgs : 0 < g_s) (hal : 0 < a_lum) (hR : 0 < Rtil) (hT : 0 < Ttil) (hε : 0 < ε) :
    let C := (4 * Real.pi / (3 * Real.log 2)) *
      (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) * a_lum ^ ((3 : ℝ) / 4)
    radErasureCeilingPower g_s a_lum Rtil Ttil / ((Rtil / Real.pi) * Ttil) =
        maxIrreversibleBitFraction g_s a_lum Rtil ∧
      ((C / ε) ^ 2 < Rtil → maxIrreversibleBitFraction g_s a_lum Rtil < ε) := by
  intro C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi_pos.ne'
  have hR0 : Rtil ≠ 0 := hR.ne'
  have hT0 : Ttil ≠ 0 := hT.ne'
  have hR_sub : Rtil ^ ((1 : ℝ) / 2) / Rtil = Rtil ^ (-(1 : ℝ) / 2) := by
    have h_eq : Rtil ^ ((1 : ℝ) / 2) / Rtil ^ (1 : ℝ) = Rtil ^ ((1 : ℝ) / 2 - 1) :=
      (Real.rpow_sub hR ((1 : ℝ) / 2) 1).symm
    rw [Real.rpow_one] at h_eq
    rw [h_eq]
    norm_num
  refine ⟨?_, ?_⟩
  · dsimp only [radErasureCeilingPower, maxIrreversibleBitFraction]
    rw [← hR_sub]
    field_simp
  · intro h_large
    have hC_pos : 0 < C := by
      dsimp only [C]
      have h1 : 0 < (Real.pi ^ 3 * g_s / 30) ^ ((1 : ℝ) / 4) :=
        Real.rpow_pos_of_pos (by positivity) _
      have h2 : 0 < a_lum ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hal _
      positivity
    have h_ce_pos : 0 < C / ε := div_pos hC_pos hε
    have h_sqrt_lt : ((C / ε) ^ 2) ^ ((1 : ℝ) / 2) < Rtil ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow (by positivity) h_large (by norm_num)
    have h_lhs_simp : ((C / ε) ^ 2) ^ ((1 : ℝ) / 2) = C / ε := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h_ce_pos.le]
      norm_num
    rw [h_lhs_simp] at h_sqrt_lt
    have hR12_pos : 0 < Rtil ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hR _
    have h_neg : Rtil ^ (-(1 : ℝ) / 2) = (Rtil ^ ((1 : ℝ) / 2))⁻¹ := by
      have hexp : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by norm_num
      rw [hexp, Real.rpow_neg hR.le]
    have h_frac_eq : maxIrreversibleBitFraction g_s a_lum Rtil = C / Rtil ^ ((1 : ℝ) / 2) := by
      dsimp only [maxIrreversibleBitFraction, C]
      rw [h_neg, ← div_eq_mul_inv]
    rw [h_frac_eq, div_lt_iff₀ hR12_pos]
    have h_mul := (div_lt_iff₀ hε).mp h_sqrt_lt
    linarith

/-! ### Part 3: Reeb--Wolf Split, Huygens Flux Conservation & Local CHSH Bound -/

/-- **Reeb--Wolf Decoherence vs. Landauer Erasure Non-Negativity Split**:
Given the exact Reeb--Wolf identity `dS_A + Q_B / (k_B T) = I_AB + D_rel` with `k_B, T > 0`,
`I_AB ≥ 0`, and `D_rel ≥ 0`:
1. `Q_B ≥ k_B T (-dS_A)` universally.
2. Active net erasure (`dS_A < 0`) strictly forces positive heat export `Q_B > 0`.
3. Pure decoherence (`dS_A ≥ 0`) constructively admits a zero-heat (`Q_B = 0`) Reeb--Wolf solution
   with `I_AB = dS_A ≥ 0` and `D_rel = 0`. -/
theorem reeb_wolf_decoherence_vs_erasure_split {kB T dS_A Q_B I_AB D_rel : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hI : 0 ≤ I_AB) (hD : 0 ≤ D_rel)
    (hRW : dS_A + Q_B / (kB * T) = I_AB + D_rel) :
    kB * T * (-dS_A) ≤ Q_B ∧
      (dS_A < 0 → 0 < Q_B) ∧
      (0 ≤ dS_A → ∃ Q0 I0 D0 : ℝ, Q0 = 0 ∧ 0 ≤ I0 ∧ 0 ≤ D0 ∧
        dS_A + Q0 / (kB * T) = I0 + D0) := by
  have hkBT : 0 < kB * T := mul_pos hkB hT
  have h_sum_nn : 0 ≤ dS_A + Q_B / (kB * T) := by linarith
  have h_div_ge : -dS_A ≤ Q_B / (kB * T) := by linarith
  have h_landauer : kB * T * (-dS_A) ≤ Q_B := by
    have hm := (le_div_iff₀ hkBT).mp h_div_ge
    linarith
  refine ⟨h_landauer, ?_, ?_⟩
  · intro hdS_neg
    have h_pos_lhs : 0 < kB * T * (-dS_A) := mul_pos hkBT (neg_pos.mpr hdS_neg)
    linarith
  · intro hdS_nn
    refine ⟨0, dS_A, 0, rfl, hdS_nn, le_rfl, ?_⟩
    ring

/-- **Huygens Spherical-Shell Normed Flux Conservation**:
On any normed `ℝ`-vector space `E` (including `ℝ`, `ℂ`, `Quaternion ℝ`, and multi-component spinor
spaces) and separately for `Complex.normSq`, the `1/r` spherical-wave amplitude
`Ψ(r) = (r₀ / r) • χ` conserves `4π r² ‖Ψ(r)‖² = 4π r₀² ‖χ‖²` identically for all `r ≠ 0`. -/
theorem huygens_spherical_shell_flux_conservation
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (chi : E) (chi_c : ℂ) (r0 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    4 * Real.pi * r ^ 2 * ‖(r0 / r) • chi‖ ^ 2 = 4 * Real.pi * r0 ^ 2 * ‖chi‖ ^ 2 ∧
      4 * Real.pi * r ^ 2 * Complex.normSq ((r0 / r : ℂ) * chi_c) =
        4 * Real.pi * r0 ^ 2 * Complex.normSq chi_c := by
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  · have h_cast : (r0 / r : ℂ) = ((r0 / r : ℝ) : ℂ) := by push_cast; rfl
    rw [h_cast, map_mul, Complex.normSq_ofReal]
    field_simp

/-- **Deterministic Local CHSH Bound & Tsirelson Violation (`|S_CHSH| ≤ 2 < 2 √2`)**:
1. For binary local outcomes `a₀², a₁², b₀², b₁² = 1`, `(a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁)² = 4`
   identically, hence `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| = 2 ≤ 2`.
2. More generally, for all bounded local responses `|a₀|, |a₁|, |b₀|, |b₁| ≤ 1`,
   `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2`.
3. Quantum Tsirelson ceiling strictly exceeds the classical Bell--CHSH limit: `2 < 2 √2`. -/
theorem deterministic_local_chsh_bound_and_tsirelson_gap :
    (∀ a0 a1 b0 b1 : ℝ, a0 ^ 2 = 1 → a1 ^ 2 = 1 → b0 ^ 2 = 1 → b1 ^ 2 = 1 →
        (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) ^ 2 = 4 ∧
          |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2) ∧
      (∀ a0 a1 b0 b1 : ℝ, |a0| ≤ 1 → |a1| ≤ 1 → |b0| ≤ 1 → |b1| ≤ 1 →
        |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2) ∧
      2 < 2 * Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a0 a1 b0 b1 ha0 ha1 hb0 hb1
    have hsq : (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) ^ 2 = 4 := by
      linear_combination (b0 + b1) ^ 2 * ha0 + (b0 - b1) ^ 2 * ha1 +
        (2 + 2 * a0 * a1) * hb0 + (2 - 2 * a0 * a1) * hb1
    refine ⟨hsq, ?_⟩
    have habs_sq : |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ^ 2 ≤ 2 ^ 2 := by
      rw [sq_abs, hsq]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) habs_sq
  · intro a0 a1 b0 b1 ha0 ha1 hb0 hb1
    have h_tri : |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ |b0 + b1| + |b0 - b1| := by
      have h_eq : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 =
          a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
      rw [h_eq]
      calc
        |a0 * (b0 + b1) + a1 * (b0 - b1)| ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| :=
          abs_add_le _ _
        _ = |a0| * |b0 + b1| + |a1| * |b0 - b1| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |b0 + b1| + 1 * |b0 - b1| :=
          add_le_add (mul_le_mul_of_nonneg_right ha0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
        _ = |b0 + b1| + |b0 - b1| := by ring
    have hb0_bounds := abs_le.mp hb0
    have hb1_bounds := abs_le.mp hb1
    rcases le_total (b0 + b1) 0 with hsum | hsum <;>
      rcases le_total (b0 - b1) 0 with hdiff | hdiff
    · rw [abs_of_nonpos hsum, abs_of_nonpos hdiff] at h_tri
      linarith
    · rw [abs_of_nonpos hsum, abs_of_nonneg hdiff] at h_tri
      linarith
    · rw [abs_of_nonneg hsum, abs_of_nonpos hdiff] at h_tri
      linarith
    · rw [abs_of_nonneg hsum, abs_of_nonneg hdiff] at h_tri
      linarith
  · have h_lt : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have h1_lt : 1 < Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h_lt
    linarith

/-- **Instantaneous Weyl-Frame Period Dilation and First-Order Disk Velocity Skew**
(`thm:weyl_flat_cosmology`(i), Eq.~\eqref{eq:weyl_observables}):
For positive emission and observation clock rates `τ'_e, τ'_o > 0`, redshift
`1 + z = τ'_o / τ'_e`, instantaneous rest-frame period `P > 0`, and first-order Doppler velocity split `Δv`:
1. `P_obs = τ'_o · (P / τ'_e) = (1 + z) P` (differential conversion `dτ_o = (1 + z) dτ_e`).
2. `Δz / (1 + z) = Δv / c` identically, with no distance dependence. -/
theorem weyl_period_dilation_and_disk_skew
    {tp_o tp_e P dv c : ℝ}
    (htpo : 0 < tp_o) (htpe : 0 < tp_e) (hc : 0 < c) :
    let z := tp_o / tp_e - 1
    let P_obs := tp_o * (P / tp_e)
    let z_plus := (1 + z) * (1 + dv / (2 * c)) - 1
    let z_minus := (1 + z) * (1 - dv / (2 * c)) - 1
    P_obs = (1 + z) * P ∧ (z_plus - z_minus) / (1 + z) = dv / c := by
  dsimp only
  have h1pz : 1 + (tp_o / tp_e - 1) = tp_o / tp_e := by ring
  refine ⟨?_, ?_⟩
  · rw [h1pz]; field_simp
  · rw [h1pz]; field_simp; ring

/-- **Merged-Bijection Coproduct SBNI Lemma** (`prop:coproduct_content_independence`(i)):
For bijections `f₁ : X₁ → Y` and `f₂ : X₂ → Y` onto a nonempty codomain `Y`, the coproduct
map `Sum.elim f₁ f₂ : X₁ ⊕ X₂ → Y` is surjective but not injective (SBNI). -/
theorem merged_bijection_coproduct_sbni
    {X₁ X₂ Y : Type*} [Nonempty Y]
    {f₁ : X₁ → Y} {f₂ : X₂ → Y}
    (hf₁ : Function.Bijective f₁) (hf₂ : Function.Bijective f₂) :
    Function.Surjective (Sum.elim f₁ f₂) ∧ ¬ Function.Injective (Sum.elim f₁ f₂) := by
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x₁, hx₁⟩ := hf₁.2 y
    exact ⟨Sum.inl x₁, hx₁⟩
  · intro hinj
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨x₁, hx₁⟩ := hf₁.2 y
    obtain ⟨x₂, hx₂⟩ := hf₂.2 y
    have heq : Sum.elim f₁ f₂ (Sum.inl x₁) = Sum.elim f₁ f₂ (Sum.inr x₂) := by
      simp [hx₁, hx₂]
    cases hinj heq

/-- **Exact GR Gravitational Back-Pressure Ceilings and Quasistatic Evaporation-Integrated Hawking ML Budget**
(`prop:grav_backpressure_hawking`, Eqs.~\eqref{eq:grav_backpressure_ceilings}--
\eqref{eq:hawking_ml_budget}):
1. Israel thin shell: `2 √(1-x) (1 - √(1-x)) ≤ 1/2` on `[0, 1]`, attained at `x = 3/4`
   with `w_shell(3/4) = 1/4`, and strictly `< x` on `(0, 1)`.
2. Surface test clock: `x √(1-x) ≤ 2/(3 √3)` on `[0, 1]`, attained at photon sphere `x = 2/3`,
   and strictly `< 2 √(1-x) (1 - √(1-x))` on `(0, 1)`.
3. Schwarzschild constant-density interior central clock: `x ((3/2) √(1-x) - 1/2)` vanishes at Buchdahl limit `x = 8/9`
   and has critical root `x*_ctr = (52 - 4 √7) / 81 ∈ (0, 8/9)` solving `81 x² - 104 x + 32 = 0`.
4. Quasistatic two-polarization (g_* = 2) horizon-area blackbody evaporation-integrated Hawking ML budget:
   `(3/4) · ν_max(R) · t_Haw^BB(R) = 480 (R/ℓ_P)⁴ = (480 (ln 2)² / π²) N_BH(R)²`. -/
theorem grav_backpressure_shell_test_central_and_hawking_budget
    {ℏ c G R : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) (hR : 0 < R) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        2 * Real.sqrt (1 - x) * (1 - Real.sqrt (1 - x)) ≤ 1 / 2) ∧
      (2 * Real.sqrt (1 - (3 / 4 : ℝ)) * (1 - Real.sqrt (1 - (3 / 4 : ℝ))) = 1 / 2 ∧
        (1 - Real.sqrt (1 - (3 / 4 : ℝ))) / (4 * Real.sqrt (1 - (3 / 4 : ℝ))) = 1 / 4) ∧
      (∀ x : ℝ, 0 < x → x < 1 →
        x * Real.sqrt (1 - x) < 2 * Real.sqrt (1 - x) * (1 - Real.sqrt (1 - x)) ∧
          2 * Real.sqrt (1 - x) * (1 - Real.sqrt (1 - x)) < x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * Real.sqrt (1 - x) ≤ 2 / (3 * Real.sqrt 3)) ∧
      ((2 / 3 : ℝ) * Real.sqrt (1 - (2 / 3 : ℝ)) = 2 / (3 * Real.sqrt 3)) ∧
      ((8 / 9 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (1 - (8 / 9 : ℝ)) - 1 / 2) = 0 ∧
        81 * ((52 - 4 * Real.sqrt 7) / 81) ^ 2 - 104 * ((52 - 4 * Real.sqrt 7) / 81) + 32 = 0) ∧
      (let lP := Real.sqrt (ℏ * G / c ^ 3)
       let M0 := R * c ^ 2 / (2 * G)
       let nu_max := 2 * (R * c ^ 4 / (2 * G)) / (Real.pi * ℏ)
       let t_Haw := 5120 * Real.pi * G ^ 2 * M0 ^ 3 / (ℏ * c ^ 4)
       let NBH := Real.pi * R ^ 2 / (lP ^ 2 * Real.log 2)
       (3 / 4 : ℝ) * nu_max * t_Haw = 480 * (R / lP) ^ 4 ∧
         (3 / 4 : ℝ) * nu_max * t_Haw = 480 * (Real.log 2) ^ 2 / Real.pi ^ 2 * NBH ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt14 : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
    have h : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hsqrt19 : Real.sqrt (1 - (8 / 9 : ℝ)) = 1 / 3 := by
    have h : (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hsqrt7_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ _
    nlinarith [sq_nonneg (Real.sqrt (1 - x) - 1 / 2)]
  · rw [hsqrt14]; norm_num
  · intro x hx0 hx1
    set a := Real.sqrt (1 - x) with ha_def
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha_sq : a ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have ha_lt1 : a < 1 := by nlinarith
    have h1ma_pos : 0 < 1 - a := by linarith
    have hx_eq : x = (1 - a) * (1 + a) := by nlinarith
    constructor
    · have hprod : 0 < a * (1 - a) := mul_pos ha_pos h1ma_pos
      nlinarith
    · nlinarith
  · intro x hx0 hx1
    have h1mx : 0 ≤ 1 - x := by linarith
    have hprod_nn : 0 ≤ x * Real.sqrt (1 - x) := mul_nonneg hx0 (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ 2 / (3 * Real.sqrt 3) := by positivity
    have hsq : (x * Real.sqrt (1 - x)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mx, div_pow, mul_pow, hsqrt3_sq]
      have hfact : (4 : ℝ) / 27 - x ^ 2 * (1 - x) = (x - 2 / 3) ^ 2 * (x + 1 / 3) := by ring
      have hnn : 0 ≤ (x - 2 / 3) ^ 2 * (x + 1 / 3) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    nlinarith
  · have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [h13, Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  · constructor
    · rw [hsqrt19]; norm_num
    · linear_combination (16 / 81 : ℝ) * hsqrt7_sq
  · dsimp only
    have hlP_pos : 0 < Real.sqrt (ℏ * G / c ^ 3) := by positivity
    have hlP_sq : (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 = ℏ * G / c ^ 3 :=
      Real.sq_sqrt (by positivity)
    have hlP_4 : (Real.sqrt (ℏ * G / c ^ 3)) ^ 4 = (ℏ * G / c ^ 3) ^ 2 := by
      calc
        (Real.sqrt (ℏ * G / c ^ 3)) ^ 4 = ((Real.sqrt (ℏ * G / c ^ 3)) ^ 2) ^ 2 := by ring
        _ = (ℏ * G / c ^ 3) ^ 2 := by rw [hlP_sq]
    refine ⟨?_, ?_⟩
    · rw [div_pow R (Real.sqrt (ℏ * G / c ^ 3)) 4, hlP_4]; field_simp; ring
    · rw [div_pow (Real.pi * R ^ 2) _ 2, mul_pow, hlP_sq]; field_simp; ring

/-- **Proposition `prop:temporal_accel_flatness_ledger` (Section V): Temporal acceleration vs.
spatial expansion — Sandage–Loeb redshift drift, conformal-frame Friedmann clock-rate ODE,
horizon-scale Bekenstein–Landauer first law (`S_BH * T_GH = M_H * c^2 = (1/2) N^3 ℏ H`), and
exact volume-consistent bulk Landauer relaxation ODE.** -/
theorem temporal_accel_drift_conformal_friedmann_bl_and_relaxation
    {ℏ G c kB H τ'e τ''o τ''e ρr0 ρm0 Λ N Ustar U0 f z : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hkB : 0 < kB) (hH : 0 < H)
    (hτ'e : 0 < τ'e) (hN : 0 < N) (hU0 : 0 < U0) (hz : 0 < 1 + z) :
    -- (i) Sandage–Loeb drift equivalence at τ'(t_o) = 1:
    -- (1 + z) * (τ''_o / 1 - τ''_e / τ'_e) = (1 + z) * H_0 - H_e
    (let onePlusZ := 1 / τ'e
     let H0 := τ''o
     let He := τ''e / τ'e ^ 2
     onePlusZ * (τ''o / 1 - τ''e / τ'e) = onePlusZ * H0 - He) ∧
    -- (ii) Conformal-frame Friedmann clock-rate equivalence (multiplying by τ'^4):
    ((τ''e / τ'e ^ 2) ^ 2 =
        (8 * Real.pi * G / 3) * (ρr0 / τ'e ^ 4 + ρm0 / τ'e ^ 3) + Λ * c ^ 2 / 3 ↔
      τ''e ^ 2 =
        (8 * Real.pi * G / 3) * (ρr0 + ρm0 * τ'e) + (Λ * c ^ 2 / 3) * τ'e ^ 4) ∧
    -- (iii) Horizon-scale Bekenstein–Landauer break-even & integrated first law:
    (let lP := Real.sqrt (ℏ * G / c ^ 3)
     let RH := c / H
     let TGH := ℏ * H / (2 * Real.pi * kB)
     let Smin := 2 * Real.pi * kB
     let Ncells := (1 / 2 : ℝ) * (RH / lP) ^ 2
     let SBH := Real.pi * kB * (RH / lP) ^ 2
     let MH := c ^ 3 / (2 * G * H)
     ℏ * H ^ 2 - H * (ℏ * H) = 0 ∧
     TGH * Smin = ℏ * H ∧
     Ncells * (ℏ * H) = SBH * TGH ∧
     SBH * TGH = (ℏ * H / 2) * (RH / lP) ^ 2 ∧
     SBH * TGH = c ^ 5 / (2 * G * H) ∧
     SBH * TGH = MH * c ^ 2 ∧
     (Real.pi * N ^ 3 * kB) * TGH = (1 / 2 : ℝ) * N ^ 3 * ℏ * H) ∧
    -- (iv) Exact bulk Landauer relaxation ODE solution & T(z)^4 scaling:
    (∀ a : ℝ → ℝ, ∀ τ a' : ℝ,
      a τ ≠ 0 → HasDerivAt a a' τ →
      HasDerivAt (fun s => Ustar + (U0 - Ustar) / a s)
        ((a' / a τ) * Ustar - (a' / a τ) * (Ustar + (U0 - Ustar) / a τ)) τ) ∧
    ((Ustar + (U0 - Ustar) / (1 / (1 + z))) / (1 / (1 + z)) ^ 3 / U0 =
      (1 + z) ^ 3 * (Ustar / U0 + (1 - Ustar / U0) * (1 + z))) ∧
    ((1 + z) ^ 3 * (f + (1 - f) * (1 + z)) - (1 + z) ^ 4 =
      f * (1 + z) ^ 3 * (1 - (1 + z))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlP_sq : (Real.sqrt (ℏ * G / c ^ 3)) ^ 2 = ℏ * G / c ^ 3 :=
    Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; field_simp
  · have hτ4 : τ'e ^ 4 ≠ 0 := by positivity
    constructor
    · intro h
      have hmul := congrArg (fun x => τ'e ^ 4 * x) h
      have hL : τ'e ^ 4 * (τ''e / τ'e ^ 2) ^ 2 = τ''e ^ 2 := by field_simp
      have hR : τ'e ^ 4 * ((8 * Real.pi * G / 3) * (ρr0 / τ'e ^ 4 + ρm0 / τ'e ^ 3) +
          Λ * c ^ 2 / 3) =
          (8 * Real.pi * G / 3) * (ρr0 + ρm0 * τ'e) + (Λ * c ^ 2 / 3) * τ'e ^ 4 := by
        field_simp
      linarith
    · intro h
      have hdiv := congrArg (fun x => x / τ'e ^ 4) h
      have hL : τ''e ^ 2 / τ'e ^ 4 = (τ''e / τ'e ^ 2) ^ 2 := by field_simp
      have hR : ((8 * Real.pi * G / 3) * (ρr0 + ρm0 * τ'e) + (Λ * c ^ 2 / 3) * τ'e ^ 4) /
          τ'e ^ 4 =
          (8 * Real.pi * G / 3) * (ρr0 / τ'e ^ 4 + ρm0 / τ'e ^ 3) + Λ * c ^ 2 / 3 := by
        field_simp
      linarith
  · dsimp only
    refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · field_simp
    · rw [div_pow (c / H) _ 2, hlP_sq]; field_simp
    · rw [div_pow (c / H) _ 2, hlP_sq]; field_simp
    · field_simp
  · intro a τ a' ha hda
    have h1 : HasDerivAt (fun s => (U0 - Ustar) / a s)
        (-((U0 - Ustar) * a' / a τ ^ 2)) τ := by
      have hinv := hda.inv ha
      have hmul := hinv.const_mul (U0 - Ustar)
      convert hmul using 1
      · funext s; simp [div_eq_mul_inv]
      · field_simp
    have h2 := h1.const_add Ustar
    convert h2 using 1
    field_simp; ring
  · field_simp
  · ring

/-- **Schwarzschild Constant-Density Interior Analytic Ordering & Unsquared Central Critical Root**
(`prop:grav_backpressure_hawking`(i)):
1. Unsquared critical condition `3(2 - 3x) = 2 √(1 - x)` is satisfied at
   `x*_ctr = (52 - 4 √7) / 81 ∈ (0, 2/3)`, whereas the second quadratic root
   `x_ext = (52 + 4 √7) / 81` also lies in `(2/3, 8/9)` and fails `3(2 - 3x) ≥ 0` (spurious).
2. Proper-volume factor excess `h_V(θ) = 3(θ - cos θ sin θ) - 2 sin³ θ` has exact derivative
   `h_V'(θ) = 6 sin² θ (1 - cos θ) > 0` for `0 < θ` with `cos θ < 1`, hence `h_V(θ) > 0`
   (`γ_V(x) > 1`) across `(0, arccos(1/3))`.
3. Fluid-versus-shell ordering function `G_ord(θ) = (2 / cos θ + 8 - cos θ) sin θ - 9 θ` has exact
   derivative `G_ord'(θ) = 2 (1 - cos θ)² (1 + 2 cos θ - cos² θ) / cos² θ > 0` across
   `(0, arccos(1/3))`, proving `ν_coord^{fluid,prop}(x) < ν_coord^{shell}(x)` analytically on
   `(0, 8/9)`. -/
theorem schwarzschild_interior_analytic_ordering_and_unsquared_root :
    (let x_ctr := (52 - 4 * Real.sqrt 7) / 81
     let x_ext := (52 + 4 * Real.sqrt 7) / 81
     0 < x_ctr ∧ x_ctr < 2 / 3 ∧
       3 * (2 - 3 * x_ctr) = 2 * Real.sqrt (1 - x_ctr) ∧
       2 / 3 < x_ext ∧ x_ext < 8 / 9 ∧
       81 * x_ext ^ 2 - 104 * x_ext + 32 = 0 ∧
       3 * (2 - 3 * x_ext) < 0) ∧
    (∀ θ : ℝ, HasDerivAt (fun t => 3 * (t - Real.cos t * Real.sin t) - 2 * (Real.sin t) ^ 3)
        (6 * (Real.sin θ) ^ 2 * (1 - Real.cos θ)) θ) ∧
    (∀ θ : ℝ, 0 < Real.cos θ →
      HasDerivAt (fun t => (2 / Real.cos t + 8 - Real.cos t) * Real.sin t - 9 * t)
        (2 * (1 - Real.cos θ) ^ 2 * (1 + 2 * Real.cos θ - (Real.cos θ) ^ 2) /
          (Real.cos θ) ^ 2) θ) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.arccos (1 / 3) →
      0 < 3 * (θ - Real.cos θ * Real.sin θ) - 2 * (Real.sin θ) ^ 3 ∧
      0 < (2 / Real.cos θ + 8 - Real.cos θ) * Real.sin θ - 9 * θ) := by
  have hsqrt7_sq : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsqrt7_gt : (2.6 : ℝ) < Real.sqrt 7 := by
    have hsq : (2.6 : ℝ) ^ 2 < (Real.sqrt 7) ^ 2 := by rw [hsqrt7_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have hsqrt7_lt : Real.sqrt 7 < (2.7 : ℝ) := by
    have hsq : (Real.sqrt 7) ^ 2 < (2.7 : ℝ) ^ 2 := by rw [hsqrt7_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 7]
  have h_hV_deriv : ∀ θ : ℝ,
      HasDerivAt (fun t => 3 * (t - Real.cos t * Real.sin t) - 2 * (Real.sin t) ^ 3)
        (6 * (Real.sin θ) ^ 2 * (1 - Real.cos θ)) θ := by
    intro θ
    have hcs : HasDerivAt (fun t => Real.cos t * Real.sin t)
        (-Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ) θ :=
      (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)
    have h1 : HasDerivAt (fun t => 3 * (t - Real.cos t * Real.sin t))
        (3 * (1 - (-Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ))) θ :=
      ((hasDerivAt_id θ).sub hcs).const_mul 3
    have h2 : HasDerivAt (fun t => 2 * (Real.sin t) ^ 3)
        (2 * (3 * (Real.sin θ) ^ 2 * Real.cos θ)) θ := by
      have hp := ((Real.hasDerivAt_sin θ).pow 3).const_mul 2
      exact hp.congr_deriv (by push_cast; ring)
    refine (h1.sub h2).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination -3 * hsc
  have h_G_deriv : ∀ θ : ℝ, 0 < Real.cos θ →
      HasDerivAt (fun t => (2 / Real.cos t + 8 - Real.cos t) * Real.sin t - 9 * t)
        (2 * (1 - Real.cos θ) ^ 2 * (1 + 2 * Real.cos θ - (Real.cos θ) ^ 2) /
          (Real.cos θ) ^ 2) θ := by
    intro θ hcos
    have hcos0 : Real.cos θ ≠ 0 := hcos.ne'
    have hdiv : HasDerivAt (fun t => 2 / Real.cos t)
        ((0 * Real.cos θ - 2 * (-Real.sin θ)) / (Real.cos θ) ^ 2) θ :=
      (hasDerivAt_const θ (2 : ℝ)).div (Real.hasDerivAt_cos θ) hcos0
    have hpre : HasDerivAt (fun t => 2 / Real.cos t + 8 - Real.cos t)
        (((0 * Real.cos θ - 2 * (-Real.sin θ)) / (Real.cos θ) ^ 2 + 0) - (-Real.sin θ)) θ :=
      (hdiv.add (hasDerivAt_const θ (8 : ℝ))).sub (Real.hasDerivAt_cos θ)
    have hprod := hpre.mul (Real.hasDerivAt_sin θ)
    have hlin : HasDerivAt (fun t => 9 * t) 9 θ := by
      simpa using (hasDerivAt_id θ).const_mul (9 : ℝ)
    refine (hprod.sub hlin).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (2 + (Real.cos θ) ^ 2) * hsc
  refine ⟨?_, h_hV_deriv, h_G_deriv, ?_⟩
  · dsimp only
    refine ⟨by linarith, by linarith, ?_, by linarith, by linarith,
      by linear_combination (16 / 81 : ℝ) * hsqrt7_sq, by linarith⟩
    have hlhs_nn : 0 ≤ 3 * (2 - 3 * ((52 - 4 * Real.sqrt 7) / 81)) := by linarith
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (1 - (52 - 4 * Real.sqrt 7) / 81) := by positivity
    rw [← sq_eq_sq₀ hlhs_nn hrhs_nn]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    linear_combination (16 / 81 : ℝ) * hsqrt7_sq
  · intro θ hθ0 hθ_lt
    have harccos_lt : Real.arccos (1 / 3) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have hθ_pi2 : θ < Real.pi / 2 := lt_trans hθ_lt harccos_lt
    -- For every t ∈ (0, θ), 0 < sin t and 1/3 < cos t < 1, so both derivatives are strictly > 0.
    have h_pos_on : ∀ t ∈ Set.Ioo (0 : ℝ) θ,
        0 < Real.sin t ∧ 1 / 3 < Real.cos t ∧ Real.cos t < 1 := by
      intro t ht
      have ht_pi : t < Real.pi := by linarith [Real.pi_pos, ht.2, hθ_pi2]
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht_pi
      have ht_arc : t < Real.arccos (1 / 3) := lt_trans ht.2 hθ_lt
      have hcos_gt : 1 / 3 < Real.cos t := by
        have h1 : Real.cos (Real.arccos (1 / 3)) < Real.cos t :=
          Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨ht.1.le, ht_pi.le⟩)
            (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) ht_arc
        rwa [Real.cos_arccos (by norm_num) (by norm_num)] at h1
      have hcos_lt : Real.cos t < 1 := by
        have h1 : Real.cos t < Real.cos 0 :=
          Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
            (Set.mem_Icc.mpr ⟨ht.1.le, ht_pi.le⟩) ht.1
        rwa [Real.cos_zero] at h1
      exact ⟨hsin, hcos_gt, hcos_lt⟩
    have h_cos_pos_Icc : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 < Real.cos t := by
      intro t ht
      have ht_pi2 : t < Real.pi / 2 := lt_of_le_of_lt ht.2 hθ_pi2
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht_pi2⟩
    constructor
    · let hV : ℝ → ℝ := fun t => 3 * (t - Real.cos t * Real.sin t) - 2 * (Real.sin t) ^ 3
      have hcont : ContinuousOn hV (Set.Icc 0 θ) := by
        intro t _
        exact (h_hV_deriv t).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 0 θ, HasDerivAt hV (6 * (Real.sin t) ^ 2 * (1 - Real.cos t)) t :=
        fun t _ => h_hV_deriv t
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope hV _ hθ0 hcont hdiff
      have ⟨hsin_c, _, hcos_lt_c⟩ := h_pos_on c hc_mem
      have hd_pos : 0 < 6 * (Real.sin c) ^ 2 * (1 - Real.cos c) := by
        have h1 : 0 < (Real.sin c) ^ 2 := sq_pos_of_pos hsin_c
        have h2 : 0 < 1 - Real.cos c := by linarith
        positivity
      have h0 : hV 0 = 0 := by simp [hV]
      rw [h0, sub_zero, sub_zero] at hc_eq
      have : 0 < hV θ / θ := hc_eq ▸ hd_pos
      exact (div_pos_iff_of_pos_right hθ0).mp this
    · let G : ℝ → ℝ := fun t => (2 / Real.cos t + 8 - Real.cos t) * Real.sin t - 9 * t
      have hcont : ContinuousOn G (Set.Icc 0 θ) := by
        intro t ht
        exact (h_G_deriv t (h_cos_pos_Icc t ht)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 0 θ,
          HasDerivAt G
            (2 * (1 - Real.cos t) ^ 2 * (1 + 2 * Real.cos t - (Real.cos t) ^ 2) /
              (Real.cos t) ^ 2) t :=
        fun t ht => h_G_deriv t (h_cos_pos_Icc t ⟨ht.1.le, ht.2.le⟩)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G _ hθ0 hcont hdiff
      have ⟨_, hcos_gt_c, hcos_lt_c⟩ := h_pos_on c hc_mem
      have hcos_pos_c : 0 < Real.cos c := by linarith
      have hd_pos : 0 < 2 * (1 - Real.cos c) ^ 2 *
          (1 + 2 * Real.cos c - (Real.cos c) ^ 2) / (Real.cos c) ^ 2 := by
        have h1 : 0 < (1 - Real.cos c) ^ 2 := sq_pos_of_pos (by linarith)
        have h2 : 0 < 1 + 2 * Real.cos c - (Real.cos c) ^ 2 := by nlinarith
        have h3 : 0 < (Real.cos c) ^ 2 := sq_pos_of_pos hcos_pos_c
        positivity
      have h0 : G 0 = 0 := by simp [G]
      rw [h0, sub_zero, sub_zero] at hc_eq
      have : 0 < G θ / θ := hc_eq ▸ hd_pos
      exact (div_pos_iff_of_pos_right hθ0).mp this

end SGM.Horizons

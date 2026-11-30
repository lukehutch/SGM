import SGM.Algebra.QuaternionSpinor
import SGM.Algebra.WeylUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Polar Quaternionic Chiral Rotor, Double-Frequency Frame, Yvon--Takabayasi Invariants,
# Majorana Obstructions, and Composite Binding-Energy Equivalence (`m_g = m_i`)
(`papers/sgm_particle.tex` — `thm:bichiral_rotor`, `thm:majorana_taxonomy`,
`thm:composite_virial`)

Formalizes:
1. **Polar Quaternionic Rotor Kinematics (`ψ = √ρ R_ψ`, `R_ψ ∈ SU(2) ≅ S³ ⊂ ℍ`)**:
   - Multiplicative quaternion norm `qNormSq (p * q) = qNormSq p * qNormSq q` and unit-rotor inverse.
   - Exact polar factorization `ψ = √ρ • R_ψ` for any nonzero `ψ ∈ ℍ`.
   - Rotating orthonormal triad `u_k(R) = R e_k star R`: pure imaginary, unit norm, right-handed
     quaternionic product `u₁ u₂ = u₃`, with spin axis `u₃(R) = spinQuat R`.
   - **Exact `2ω` Double-Frequency Phase-Frame Rotation**: under right-phase Compton evolution
     `R(t) = R₀ * rightPhase (ω t)`, the spin axis `u₃(R(t)) = u₃(R₀)` is invariant while the
     transverse frame `(u₁, u₂)` rotates at exact double frequency `2ω` (and `rightPhase π = -1`
     gives the `2π` spinor sign flip while returning the triad to itself).
2. **Chiral Pair `(φ_R, φ_L)`, Zitterbewegung Mass Oscillation & Yvon--Takabayasi Identities**:
   - Rest-frame chiral mass oscillation: `|φ_R(t)|² + |φ_L(t)|²` is conserved while the chiral
     imbalance `|φ_R(t)|² - |φ_L(t)|²` oscillates at exact double frequency `2 ω₀`.
   - Quaternionic Dirac bilinears `J⁰, J, K⁰, K, S = -2 (star φ_L * φ_R).re`,
     `P = 2 (star φ_L * φ_R * e₃).re` matching the complex 4-spinor bilinears `ψ̄ ψ`, `ψ̄ i γ⁵ ψ`
     under the canonical convention `φ_R = spinorToQuat ξ_R`, `φ_L = -spinorToQuat ξ_L`.
   - **Exact Yvon--Takabayasi / Fierz Identities**:
     `(J⁰)² - |J|² = S² + P²`, `|K|² - (K⁰)² = S² + P²`, and `-J⁰ K⁰ + J · K = 0`.
3. **Majorana Conjugation `φ_L = ± φ_R e₂` & Exact Electromagnetic/Dipole Obstructions**:
   - 4-component Dirac charge conjugation involution `diracChargeConj σ (φ_R, φ_L) = (-σ φ_L e₂, σ φ_R e₂)`
     reusing `SGM.Algebra.majoranaConj`, with `C² = id` and fixed points `φ_L = σ φ_R e₂`.
   - Right-phase `U(1)` gauge obstruction: preserving `φ_L = σ φ_R e₂` under `rightPhase (q θ)`
     forces `q = 0` for any nonzero Majorana spinor.
   - Exact Weyl-Dirac Majorana compatibility theorem: the condition `φ_L = σ φ_R e₂` is preserved
     by time evolution, Weyl kinetic derivative, Dirac/Majorana mass `m`, and gravitational lapse `α`,
     while forcing electric charge `q = 0`, magnetic dipole moment `μ = 0`, and electric dipole
     moment `d_e = 0`!
4. **Composite Binding-Energy Virial Equivalence (`m_g = m_i`) with `γ_PPN` Cancellation**:
   - Exact 1PN gravitational-mass expansion for Coulomb (`2T + U = 0`), general homogeneous
     power-law (`U ∝ rⁿ`, `2T - n U = 0`), and relativistic Dirac--Coulomb (`K_Dirac + U = 0`)
     bound states: the `γ_PPN` spatial-curvature coefficient cancels identically by the virial
     theorem, proving `M_g = M_i = M_0 + E_B / c²` and composite Compton clock shift
     `ω_comp = ω_0 + E_B / ℏ`.
-/

namespace SGM.Particle

open SGM.Algebra

/-! ### Part 1: Polar Quaternionic Rotor Kinematics & Exact `2ω` Transverse Frame Rotation -/

/-- Unit-quaternion rotor predicate `R ∈ SU(2) ≅ S³ ⊂ ℍ`. -/
def IsUnitQuat (R : Quat) : Prop := qNormSq R = 1

theorem qNormSq_nonneg (q : Quat) : 0 ≤ qNormSq q := by
  unfold qNormSq; positivity

theorem qNormSq_eq_zero_iff (q : Quat) : qNormSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    unfold qNormSq at h
    have h0 : q.re = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h1 : q.imI = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h2 : q.imJ = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK]
    have h3 : q.imK = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ]
    ext <;> simp [h0, h1, h2, h3]
  · rintro rfl; simp [qNormSq]

/-- Euler's 4-square / quaternion norm multiplicativity `|p q|² = |p|² |q|²`. -/
theorem qNormSq_mul (p q : Quat) : qNormSq (p * q) = qNormSq p * qNormSq q := by
  simp [qNormSq]; ring

theorem qNormSq_star (q : Quat) : qNormSq (star q) = qNormSq q := by
  simp [qNormSq]

theorem qNormSq_smul (r : ℝ) (q : Quat) : qNormSq (r • q) = r ^ 2 * qNormSq q := by
  simp [qNormSq]; ring

theorem mul_star_eq_qNormSq (q : Quat) : q * star q = ⟨qNormSq q, 0, 0, 0⟩ := by
  ext <;> simp [qNormSq] <;> ring

theorem star_mul_eq_qNormSq (q : Quat) : star q * q = ⟨qNormSq q, 0, 0, 0⟩ := by
  ext <;> simp [qNormSq] <;> ring

theorem isUnitQuat_mul_star {R : Quat} (hR : IsUnitQuat R) : R * star R = 1 := by
  rw [mul_star_eq_qNormSq, hR]; rfl

theorem isUnitQuat_star_mul {R : Quat} (hR : IsUnitQuat R) : star R * R = 1 := by
  rw [star_mul_eq_qNormSq, hR]; rfl

theorem isUnitQuat_rightPhase (φ : ℝ) : IsUnitQuat (rightPhase φ) := by
  simp only [IsUnitQuat, qNormSq, rightPhase]
  have h := Real.cos_sq_add_sin_sq φ
  linarith

theorem isUnitQuat_mul {R₁ R₂ : Quat} (h₁ : IsUnitQuat R₁) (h₂ : IsUnitQuat R₂) :
    IsUnitQuat (R₁ * R₂) := by
  simp only [IsUnitQuat] at h₁ h₂ ⊢
  rw [qNormSq_mul, h₁, h₂, mul_one]

/-- **Polar Quaternionic Spinor Factorization (`ψ = √ρ • R_ψ`)**:
Every nonzero quaternion spinor `ψ ≠ 0` factors uniquely as `ψ = √ρ • R_ψ` with `ρ = qNormSq ψ > 0`,
`IsUnitQuat R_ψ`, and `spinQuat ψ = ρ • (R_ψ * e₃ * star R_ψ)`. -/
theorem polar_quat_factorization (ψ : Quat) (hψ : ψ ≠ 0) :
    let ρ := qNormSq ψ
    let R := (Real.sqrt ρ)⁻¹ • ψ
    (0 < ρ) ∧
    IsUnitQuat R ∧
    (ψ = Real.sqrt ρ • R) ∧
    (spinQuat ψ = ρ • spinQuat R) := by
  intro ρ R
  have hρ_pos : 0 < ρ := lt_of_le_of_ne (qNormSq_nonneg ψ) (Ne.symm (mt (qNormSq_eq_zero_iff ψ).mp hψ))
  have hs_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hs_ne : Real.sqrt ρ ≠ 0 := ne_of_gt hs_pos
  have hs_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (le_of_lt hρ_pos)
  refine ⟨hρ_pos, ?_, ?_, ?_⟩
  · simp only [IsUnitQuat, R, qNormSq_smul]
    rw [inv_pow, hs_sq]
    exact inv_mul_cancel₀ (ne_of_gt hρ_pos)
  · simp only [R, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  · have hstar : star R = (Real.sqrt ρ)⁻¹ • star ψ := by
      ext <;> simp [R]
    have hmul : ρ * ((Real.sqrt ρ)⁻¹ * (Real.sqrt ρ)⁻¹) = 1 := by
      rw [← mul_inv, ← sq, hs_sq, mul_inv_cancel₀ (ne_of_gt hρ_pos)]
    calc spinQuat ψ = (1 : ℝ) • (ψ * e3 * star ψ) := by rw [one_smul]; rfl
      _ = (ρ * ((Real.sqrt ρ)⁻¹ * (Real.sqrt ρ)⁻¹)) • (ψ * e3 * star ψ) := by rw [hmul]
      _ = ρ • (((Real.sqrt ρ)⁻¹ • ψ) * e3 * ((Real.sqrt ρ)⁻¹ • star ψ)) := by
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = ρ • spinQuat R := by rw [← hstar]; rfl

/-- Rotor-transported body-frame basis vector `u_k(R) = R * eUnit k * star R`. -/
def rotorFrame (R : Quat) (k : Fin 3) : Quat := R * eUnit k * star R

/-- The third frame axis `u₃(R)` coincides identically with the wave-function `spinQuat R`. -/
theorem rotorFrame_two_eq_spinQuat (R : Quat) : rotorFrame R 2 = spinQuat R := rfl

/-- **Orthonormal Right-Handed Triad of a Unit Quaternion Rotor**:
For any unit rotor `R` (`qNormSq R = 1`), the transported triad `u_k = R e_k star R` (`k = 0,1,2`)
consists of pure-imaginary unit quaternions satisfying the exact `SO(3)` / quaternion basis table
`u₁ u₂ = u₃`, `u₂ u₃ = u₁`, `u₃ u₁ = u₂`, and `u_k² = -1`. -/
theorem rotorFrame_orthonormal_triad {R : Quat} (hR : IsUnitQuat R) :
    (∀ k : Fin 3, (rotorFrame R k).re = 0) ∧
    (∀ k : Fin 3, qNormSq (rotorFrame R k) = 1) ∧
    (rotorFrame R 0 * rotorFrame R 1 = rotorFrame R 2) ∧
    (rotorFrame R 1 * rotorFrame R 2 = rotorFrame R 0) ∧
    (rotorFrame R 2 * rotorFrame R 0 = rotorFrame R 1) ∧
    (∀ k : Fin 3, rotorFrame R k * rotorFrame R k = -1) := by
  have hRsR : R * star R = 1 := isUnitQuat_mul_star hR
  have hsRR : star R * R = 1 := isUnitQuat_star_mul hR
  have heNorm : ∀ k : Fin 3, qNormSq (eUnit k) = 1 := by
    intro k; fin_cases k <;> simp [eUnit, e1, e2, e3, qNormSq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [rotorFrame, eUnit, e1, e2, e3] <;> ring
  · intro k
    have hRn : qNormSq R = 1 := hR
    simp only [rotorFrame, qNormSq_mul, qNormSq_star, heNorm k, hRn]
    norm_num
  · calc rotorFrame R 0 * rotorFrame R 1
        = R * e1 * (star R * R) * e2 * star R := by simp [rotorFrame, eUnit, mul_assoc]
      _ = R * (e1 * e2) * star R := by rw [hsRR, mul_one]; simp [mul_assoc]
      _ = rotorFrame R 2 := by rw [e1_mul_e2]; rfl
  · calc rotorFrame R 1 * rotorFrame R 2
        = R * e2 * (star R * R) * e3 * star R := by simp [rotorFrame, eUnit, mul_assoc]
      _ = R * (e2 * e3) * star R := by rw [hsRR, mul_one]; simp [mul_assoc]
      _ = rotorFrame R 0 := by rw [e2_mul_e3]; rfl
  · calc rotorFrame R 2 * rotorFrame R 0
        = R * e3 * (star R * R) * e1 * star R := by simp [rotorFrame, eUnit, mul_assoc]
      _ = R * (e3 * e1) * star R := by rw [hsRR, mul_one]; simp [mul_assoc]
      _ = rotorFrame R 1 := by rw [e3_mul_e1]; rfl
  · intro k
    have hsq : eUnit k * eUnit k = -1 := by
      fin_cases k
      · exact e1_sq
      · exact e2_sq
      · exact e3_sq
    calc rotorFrame R k * rotorFrame R k
        = R * eUnit k * (star R * R) * eUnit k * star R := by simp [rotorFrame, mul_assoc]
      _ = R * (eUnit k * eUnit k) * star R := by rw [hsRR, mul_one]; simp [mul_assoc]
      _ = -(R * star R) := by rw [hsq]; simp
      _ = -1 := by rw [hRsR]

/-- **Exact Double-Frequency (`2ω`) Phase-Frame Rotation & `2π` Spinor Sign-Flip Theorem**:
Under right `U(1)` Compton-phase evolution `R(t) = R₀ * rightPhase (ω * t)`:
1. The spin axis `u₃(R(t)) = u₃(R₀)` is identically time-independent;
2. The transverse frame `(u₁, u₂)` rotates in the plane orthogonal to `u₃` at the EXACT double
   frequency `2ω`:
   `u₁(R(t)) = cos(2ωt) u₁(R₀) + sin(2ωt) u₂(R₀)`,
   `u₂(R(t)) = -sin(2ωt) u₁(R₀) + cos(2ωt) u₂(R₀)`;
3. At `ω t = π`, the rotor flips sign (`R₀ * rightPhase π = -R₀`, exact spin-1/2 `2π` phase flip)
   while the entire physical triad `(u₁, u₂, u₃)` returns identically to itself! -/
theorem chiral_rotor_double_frequency (R₀ : Quat) (ω t : ℝ) :
    let Rt := R₀ * rightPhase (ω * t)
    (rotorFrame Rt 2 = rotorFrame R₀ 2) ∧
    (rotorFrame Rt 0 = Real.cos (2 * ω * t) • rotorFrame R₀ 0 +
                       Real.sin (2 * ω * t) • rotorFrame R₀ 1) ∧
    (rotorFrame Rt 1 = (-Real.sin (2 * ω * t)) • rotorFrame R₀ 0 +
                       Real.cos (2 * ω * t) • rotorFrame R₀ 1) ∧
    (R₀ * rightPhase Real.pi = -R₀ ∧ ∀ k : Fin 3, rotorFrame (R₀ * rightPhase Real.pi) k = rotorFrame R₀ k) := by
  intro Rt
  have hcos2 : Real.cos (2 * ω * t) = Real.cos (ω * t) ^ 2 - Real.sin (ω * t) ^ 2 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
  have hrot1 : rightPhase (ω * t) * e1 * star (rightPhase (ω * t)) =
      Real.cos (2 * ω * t) • e1 + Real.sin (2 * ω * t) • e2 := by
    ext <;> simp [rightPhase, e1, e2, hcos2, hsin2] <;> ring
  have hrot2 : rightPhase (ω * t) * e2 * star (rightPhase (ω * t)) =
      (-Real.sin (2 * ω * t)) • e1 + Real.cos (2 * ω * t) • e2 := by
    ext <;> simp [rightPhase, e1, e2, hcos2, hsin2] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact spinQuat_right_phase_invariant R₀ (ω * t)
  · calc rotorFrame Rt 0
        = R₀ * (rightPhase (ω * t) * e1 * star (rightPhase (ω * t))) * star R₀ := by
            simp [rotorFrame, Rt, eUnit, star_mul, mul_assoc]
      _ = R₀ * (Real.cos (2 * ω * t) • e1 + Real.sin (2 * ω * t) • e2) * star R₀ := by rw [hrot1]
      _ = Real.cos (2 * ω * t) • rotorFrame R₀ 0 + Real.sin (2 * ω * t) • rotorFrame R₀ 1 := by
            simp [rotorFrame, eUnit, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · calc rotorFrame Rt 1
        = R₀ * (rightPhase (ω * t) * e2 * star (rightPhase (ω * t))) * star R₀ := by
            simp [rotorFrame, Rt, eUnit, star_mul, mul_assoc]
      _ = R₀ * ((-Real.sin (2 * ω * t)) • e1 + Real.cos (2 * ω * t) • e2) * star R₀ := by rw [hrot2]
      _ = (-Real.sin (2 * ω * t)) • rotorFrame R₀ 0 + Real.cos (2 * ω * t) • rotorFrame R₀ 1 := by
            simp [rotorFrame, eUnit, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · have hpi : rightPhase Real.pi = -1 := by
      ext <;> simp [rightPhase]
    refine ⟨by rw [hpi, mul_neg, mul_one], ?_⟩
    intro k
    rw [hpi, mul_neg, mul_one]
    simp [rotorFrame]

/-! ### Part 2: Chiral Mass-Oscillation Invariants & Exact Yvon--Takabayasi / Fierz Identities -/

/-- **Chiral Mass-Oscillation (Zitterbewegung) Invariant Theorem**:
For a rest-frame Dirac superposition of positive- and negative-frequency eigenstates
`φ₊(t) = φ₊₀ * rightPhase (ω₀ t)` and `φ₋(t) = φ₋₀ * rightPhase (-ω₀ t)`, the chiral components
`φ_R(t) = (φ₊(t) + φ₋(t)) / √2` and `φ_L(t) = (φ₊(t) - φ₋(t)) / √2` satisfy:
1. Total probability density `|φ_R(t)|² + |φ_L(t)|² = |φ₊₀|² + |φ₋₀|²` is conserved;
2. Chiral imbalance `|φ_R(t)|² - |φ_L(t)|²` oscillates at the exact Zitterbewegung double frequency
   `2 ω₀`: `2 q₀ cos(2 ω₀ t) + 2 q₃ sin(2 ω₀ t)` where `q = star φ₊₀ * φ₋₀`! -/
theorem chiral_mass_oscillation_invariants (φp φm : Quat) (ω₀ t : ℝ) :
    let invs2 : ℝ := (Real.sqrt 2)⁻¹
    let φpt := φp * rightPhase (ω₀ * t)
    let φmt := φm * rightPhase (-(ω₀ * t))
    let φR := invs2 • (φpt + φmt)
    let φL := invs2 • (φpt - φmt)
    let q := star φp * φm
    (qNormSq φR + qNormSq φL = qNormSq φp + qNormSq φm) ∧
    (qNormSq φR - qNormSq φL =
      2 * q.re * Real.cos (2 * ω₀ * t) + 2 * q.imK * Real.sin (2 * ω₀ * t)) := by
  intro invs2 φpt φmt φR φL q
  have hs2 : invs2 ^ 2 = 1 / 2 := by
    simp only [invs2, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcs : Real.cos (ω₀ * t) ^ 2 + Real.sin (ω₀ * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω₀ * t)
  have hcos2 : Real.cos (2 * ω₀ * t) = Real.cos (ω₀ * t) ^ 2 - Real.sin (ω₀ * t) ^ 2 := by
    rw [show 2 * ω₀ * t = 2 * (ω₀ * t) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (2 * ω₀ * t) = 2 * Real.sin (ω₀ * t) * Real.cos (ω₀ * t) := by
    rw [show 2 * ω₀ * t = 2 * (ω₀ * t) by ring, Real.sin_two_mul]
  have hpara_sum : qNormSq (φpt + φmt) + qNormSq (φpt - φmt) = 2 * (qNormSq φpt + qNormSq φmt) := by
    simp [qNormSq]; ring
  have hpara_diff : qNormSq (φpt + φmt) - qNormSq (φpt - φmt) = 4 * (star φpt * φmt).re := by
    simp [qNormSq]; ring
  have hnorm_p : qNormSq φpt = qNormSq φp := by
    have hrp : qNormSq (rightPhase (ω₀ * t)) = 1 := isUnitQuat_rightPhase (ω₀ * t)
    simp only [φpt, qNormSq_mul, hrp, mul_one]
  have hnorm_m : qNormSq φmt = qNormSq φm := by
    have hrp : qNormSq (rightPhase (-(ω₀ * t))) = 1 := isUnitQuat_rightPhase (-(ω₀ * t))
    simp only [φmt, qNormSq_mul, hrp, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [φR, φL, qNormSq_smul, hs2]
    linarith [hpara_sum, hnorm_p, hnorm_m]
  · have hcross : (star φpt * φmt).re =
        q.re * Real.cos (2 * ω₀ * t) + q.imK * Real.sin (2 * ω₀ * t) := by
      simp only [φpt, φmt, q, rightPhase, Real.cos_neg, Real.sin_neg, hcos2, hsin2]
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring
    simp only [φR, φL, qNormSq_smul, hs2]
    linarith [hpara_diff, hcross]

/-- Quaternionic Dirac scalar bilinear `S_D = ψ̄ ψ = -2 Sc(star φ_L * φ_R)` in the canonical
chiral convention `φ_R = ψ_R`, `φ_L = -ψ_L` (so positive-energy rest states `φ_L = -φ_R` have
`S_D = +2 |φ_R|² = |φ_R|² + |φ_L|² > 0`). -/
def diracScalar (φR φL : Quat) : ℝ := -2 * (star φL * φR).re

/-- Quaternionic Dirac pseudoscalar bilinear `P = ψ̄ i γ⁵ ψ = +2 Sc(star φ_L * φ_R * e₃)` in the
canonical chiral convention `φ_R = ψ_R`, `φ_L = -ψ_L`. -/
def diracPseudoscalar (φR φL : Quat) : ℝ := 2 * (star φL * φR * e3).re

/-- Exact agreement of `diracScalar` and `diracPseudoscalar` with the complex 4-spinor bilinears
`ψ̄ ψ = 2 Re(ξ_R† ξ_L)` and `ψ̄ i γ⁵ ψ = 2 Im(ξ_R† ξ_L)` under `SGM.Algebra.spinorToQuat` in the
canonical chiral convention `φ_R = spinorToQuat ξ_R`, `φ_L = -spinorToQuat ξ_L`, together with
the positive-energy rest-state check (`φ_L = -φ_R ⟹ S_D = 2 |φ_R|², P = 0`). -/
theorem dirac_bilinears_match_complex_spinor (ξR ξL : Spinor2) :
    let φR := spinorToQuat ξR
    let φL := -spinorToQuat ξL
    let ip : ℂ := starRingEnd ℂ ξR.1 * ξL.1 + starRingEnd ℂ ξR.2 * ξL.2
    (diracScalar φR φL = 2 * ip.re) ∧
    (diracPseudoscalar φR φL = 2 * ip.im) ∧
    (diracScalar φR (-φR) = 2 * qNormSq φR) ∧
    (diracPseudoscalar φR (-φR) = 0) := by
  intro φR φL ip
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [diracScalar, diracPseudoscalar, φR, φL, spinorToQuat, ip, e3, qNormSq] <;> ring

/-- **Exact Yvon--Takabayasi / Fierz Bilinear Identities in Quaternions**:
For any Weyl-chiral Dirac pair `(φ_R, φ_L) ∈ ℍ × ℍ`:
- Vector 4-current: `J⁰ = |φ_R|² + |φ_L|²`, `J = s_R - s_L` (where `s_χ = spinQuat φ_χ`);
- Axial spin 4-vector: `K⁰ = |φ_R|² - |φ_L|²`, `K = s_R + s_L`;
- Scalar & pseudoscalar invariants: `S = -2 (star φ_L * φ_R).re`, `P = 2 (star φ_L * φ_R * e₃).re`.
Then identically:
1. `(J⁰)² - |J|² = S² + P²` (i.e. `-J_μ J^μ = (ψ̄ ψ)² + (ψ̄ i γ⁵ ψ)² ≥ 0`, future-timelike/null);
2. `|K|² - (K⁰)² = S² + P²` (axial spin 4-vector is spacelike/null with the same Lorentz norm);
3. `-J⁰ K⁰ + J · K = 0` (`J_μ K^μ = 0`, exact Lorentz orthogonality of 4-current and spin). -/
theorem yvon_takabayasi_fierz_identities (φR φL : Quat) :
    let J0 := qNormSq φR + qNormSq φL
    let K0 := qNormSq φR - qNormSq φL
    let sR := spinQuat φR
    let sL := spinQuat φL
    let Jsq := (sR.imI - sL.imI) ^ 2 + (sR.imJ - sL.imJ) ^ 2 + (sR.imK - sL.imK) ^ 2
    let Ksq := (sR.imI + sL.imI) ^ 2 + (sR.imJ + sL.imJ) ^ 2 + (sR.imK + sL.imK) ^ 2
    let JdotK := (sR.imI - sL.imI) * (sR.imI + sL.imI) +
                 (sR.imJ - sL.imJ) * (sR.imJ + sL.imJ) +
                 (sR.imK - sL.imK) * (sR.imK + sL.imK)
    let S := diracScalar φR φL
    let P := diracPseudoscalar φR φL
    (J0 ^ 2 - Jsq = S ^ 2 + P ^ 2) ∧
    (Ksq - K0 ^ 2 = S ^ 2 + P ^ 2) ∧
    (-J0 * K0 + JdotK = 0) := by
  intro J0 K0 sR sL Jsq Ksq JdotK S P
  have hsR_norm : sR.imI ^ 2 + sR.imJ ^ 2 + sR.imK ^ 2 = qNormSq φR ^ 2 := by
    simp [sR, spinQuat, e3, qNormSq]; ring
  have hsL_norm : sL.imI ^ 2 + sL.imJ ^ 2 + sL.imK ^ 2 = qNormSq φL ^ 2 := by
    simp [sL, spinQuat, e3, qNormSq]; ring
  -- Key quaternionic identity: `sR · sL = q₀² - q₁² - q₂² + q₃²` for `q = star φR * φL`
  have hdot : sR.imI * sL.imI + sR.imJ * sL.imJ + sR.imK * sL.imK =
      (star φR * φL).re ^ 2 - (star φR * φL).imI ^ 2 -
      (star φR * φL).imJ ^ 2 + (star φR * φL).imK ^ 2 := by
    simp [sR, sL, spinQuat, e3]; ring
  have hqnorm : (star φR * φL).re ^ 2 + (star φR * φL).imI ^ 2 +
      (star φR * φL).imJ ^ 2 + (star φR * φL).imK ^ 2 = qNormSq φR * qNormSq φL := by
    simpa [qNormSq, qNormSq_star] using qNormSq_mul (star φR) φL
  have hS_eq : S = -2 * (star φR * φL).re := by
    simp [S, diracScalar]; ring
  have hP_eq : P = 2 * (star φR * φL).imK := by
    simp [P, diracPseudoscalar, e3]; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [J0, Jsq]
    rw [hS_eq, hP_eq]
    linarith [hsR_norm, hsL_norm, hdot, hqnorm]
  · dsimp only [K0, Ksq]
    rw [hS_eq, hP_eq]
    linarith [hsR_norm, hsL_norm, hdot, hqnorm]
  · dsimp only [J0, K0, JdotK]
    linarith [hsR_norm, hsL_norm]

/-! ### Part 3: Majorana Condition `φ_L = ± φ_R e₂` & Electromagnetic/Dipole Obstructions -/

/-- 4-component Weyl-Dirac charge conjugation operator with sign `σ ∈ {+1, -1}`:
`C_σ(φ_R, φ_L) = (-σ • majoranaConj φ_L, σ • majoranaConj φ_R)`. -/
def diracChargeConj (σ : ℝ) (ψ : Quat × Quat) : Quat × Quat :=
  ((-σ) • majoranaConj ψ.2, σ • majoranaConj ψ.1)

/-- For `σ² = 1`, `diracChargeConj σ` is an exact involution whose fixed-point subspace is
precisely the Majorana condition `φ_L = σ • (φ_R * e₂)`. -/
theorem diracChargeConj_involution_and_fixed {σ : ℝ} (hσ : σ ^ 2 = 1) (ψ : Quat × Quat) :
    (diracChargeConj σ (diracChargeConj σ ψ) = ψ) ∧
    (diracChargeConj σ ψ = ψ ↔ ψ.2 = σ • majoranaConj ψ.1) := by
  have h1 : (-σ) • majoranaConj (σ • majoranaConj ψ.1) = ψ.1 := by
    calc (-σ) • majoranaConj (σ • majoranaConj ψ.1)
        = (-σ) • (σ • majoranaConj (majoranaConj ψ.1)) := by
            simp only [majoranaConj, Algebra.smul_mul_assoc]
      _ = ((-σ) * σ) • (-ψ.1) := by rw [majoranaConj_sq, smul_smul]
      _ = (σ ^ 2) • ψ.1 := by rw [smul_neg, ← neg_smul]; congr 1; ring
      _ = ψ.1 := by rw [hσ, one_smul]
  have h2 : σ • majoranaConj ((-σ) • majoranaConj ψ.2) = ψ.2 := by
    calc σ • majoranaConj ((-σ) • majoranaConj ψ.2)
        = σ • ((-σ) • majoranaConj (majoranaConj ψ.2)) := by
            simp only [majoranaConj, Algebra.smul_mul_assoc]
      _ = (σ * (-σ)) • (-ψ.2) := by rw [majoranaConj_sq, smul_smul]
      _ = (σ ^ 2) • ψ.2 := by rw [smul_neg, ← neg_smul]; congr 1; ring
      _ = ψ.2 := by rw [hσ, one_smul]
  refine ⟨Prod.ext h1 h2, ?_⟩
  constructor
  · intro h
    exact (Prod.mk.inj h).2.symm
  · intro hfix
    apply Prod.ext
    · dsimp only [diracChargeConj]
      rw [hfix]; exact h1
    · exact hfix.symm

/-- Right-phase commutation rule with `majoranaConj`:
`majoranaConj (φ * rightPhase α) = majoranaConj φ * rightPhase (-α)`. -/
theorem majoranaConj_rightPhase (φ : Quat) (α : ℝ) :
    majoranaConj (φ * rightPhase α) = majoranaConj φ * rightPhase (-α) := by
  ext <;> simp [majoranaConj, rightPhase, e2, Real.cos_neg, Real.sin_neg] <;> ring

/-- **Majorana `U(1)` Right-Phase Gauge Obstruction**:
If a nonzero chiral pair `(φ_R, φ_L)` satisfies the Majorana condition `φ_L = σ • (φ_R * e₂)`
(`σ² = 1`) and remains Majorana under `U(1)` right-phase gauge transformations
`(φ_R, φ_L) ↦ (φ_R * rightPhase (q θ), φ_L * rightPhase (q θ))` for all `θ ∈ ℝ`, then `q = 0`! -/
theorem majorana_forbids_u1_charge {σ q : ℝ} (hσ : σ ^ 2 = 1)
    (φR φL : Quat) (hφR : φR ≠ 0)
    (hMaj : φL = σ • majoranaConj φR)
    (hGauge : ∀ θ : ℝ,
      φL * rightPhase (q * θ) = σ • majoranaConj (φR * rightPhase (q * θ))) :
    q = 0 := by
  by_contra hq
  have hθ := hGauge (Real.pi / (2 * q))
  have harg : q * (Real.pi / (2 * q)) = Real.pi / 2 := by field_simp [hq]
  rw [harg, hMaj, majoranaConj_rightPhase] at hθ
  have hrp_pos : rightPhase (Real.pi / 2) = e3 := by
    ext <;> simp [rightPhase, e3, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrp_neg : rightPhase (-(Real.pi / 2)) = -e3 := by
    ext <;> simp [rightPhase, e3, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hrp_pos, hrp_neg] at hθ
  -- hθ says `(σ • (φR * e2)) * e3 = σ • ((φR * e2) * (-e3))`, hence `2 • (σ • (φR * e2) * e3) = 0`
  have hzero : (σ • majoranaConj φR) * e3 = 0 := by
    have hneg : (σ • majoranaConj φR) * e3 = -((σ • majoranaConj φR) * e3) := by
      simpa [Algebra.smul_mul_assoc, mul_neg] using hθ
    have h2 : (2 : ℝ) • ((σ • majoranaConj φR) * e3) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm0 : qNormSq ((σ • majoranaConj φR) * e3) = 0 := by
    rw [hzero]; simp [qNormSq]
  have he3 : qNormSq e3 = 1 := by simp [qNormSq, e3]
  rw [qNormSq_mul, he3, mul_one, qNormSq_smul, hσ, one_mul, majoranaConj_normSq] at hnorm0
  exact hφR ((qNormSq_eq_zero_iff φR).mp hnorm0)

/-- **Majorana Spin-Opposite Identity**:
Under `majoranaConj`, the spin density flips sign: `spinQuat (majoranaConj φ) = -spinQuat φ`. -/
theorem majoranaConj_spinQuat_neg (φ : Quat) :
    spinQuat (majoranaConj φ) = -spinQuat φ := by
  ext <;> simp [spinQuat, majoranaConj, e2, e3] <;> ring

/-- **Weyl-Dirac Majorana Compatibility & Exact Zero-Charge / Zero-Dipole Theorem**:
Consider the coupled quaternionic Weyl-Dirac equations with lapse `α`, mass `m`, scalar electric
potential `q Φ`, Pauli magnetic dipole moment `μ` in field `B`, and electric dipole moment `d_e`
in field `E`:
- Eq. R: `-ℏ (∂_t φ_R) e₃ = α (ℏ c D_x φ_R + m c² φ_L) + q Φ φ_R + μ (B·e) φ_L e₃ + d_e (E·e) φ_L`
- Eq. L: `-ℏ (∂_t φ_L) e₃ = α (-ℏ c D_x φ_L + m c² φ_R) + q Φ φ_L + μ (B·e) φ_R e₃ - d_e (E·e) φ_R`.
When the Majorana constraint `φ_L = σ • (φ_R * e₂)` (`σ² = 1`, with matching `∂_t φ_L = σ • (∂_t φ_R * e₂)`
and `D_x φ_L = σ • (D_x φ_R * e₂)`) is imposed:
1. Time evolution, Weyl kinetic derivative, Dirac/Majorana mass `m`, and gravitational lapse `α`
   map Eq. R identically into Eq. L (exact Majorana compatibility!);
2. Comparing the remaining terms of Eq. L with Eq. R multiplied on the right by `-σ e₂` forces:
   `q Φ φ_L + μ (B·e) φ_R e₃ - d_e (E·e) φ_R = 0` identically!
3. Testing pure potential (`μ = d_e = 0`), pure magnetic (`q = d_e = 0`), or pure electric
   (`q = μ = 0`) backgrounds on any nonzero spinor `φ_R ≠ 0` forces `q = 0`, `μ = 0`, and `d_e = 0`! -/
theorem majorana_weyl_dirac_compatibility_and_zero_moments
    {σ ℏ c α m q Φ μ d_e : ℝ} (hσ : σ ^ 2 = 1)
    (φR dtφR DxφR : Quat) (Bvec Evec : Fin 3 → ℝ)
    (hEqR : -(ℏ • (dtφR * e3)) =
      α • ((ℏ * c) • DxφR + (m * c ^ 2) • (σ • majoranaConj φR)) +
      (q * Φ) • φR + μ • (vecQuat Bvec * (σ • majoranaConj φR) * e3) +
      d_e • (vecQuat Evec * (σ • majoranaConj φR)))
    (hEqL : -(ℏ • ((σ • majoranaConj dtφR) * e3)) =
      α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR) +
      (q * Φ) • (σ • majoranaConj φR) + μ • (vecQuat Bvec * φR * e3) -
      d_e • (vecQuat Evec * φR)) :
    -- (1) Exact vanishing of the combined EM/dipole obstruction term:
    ((q * Φ) • (σ • majoranaConj φR) + μ • (vecQuat Bvec * φR * e3) -
      d_e • (vecQuat Evec * φR) = 0) ∧
    -- (2) Pure electrostatic potential (`μ = 0, d_e = 0, Φ ≠ 0, φR ≠ 0`) forces `q = 0`:
    (μ = 0 → d_e = 0 → Φ ≠ 0 → φR ≠ 0 → q = 0) ∧
    -- (3) Pure magnetic field (`q = 0, d_e = 0, |B|² ≠ 0, φR ≠ 0`) forces `μ = 0`:
    (q = 0 → d_e = 0 → Bvec 0 ^ 2 + Bvec 1 ^ 2 + Bvec 2 ^ 2 ≠ 0 → φR ≠ 0 → μ = 0) ∧
    -- (4) Pure electric field (`q = 0, μ = 0, |E|² ≠ 0, φR ≠ 0`) forces `d_e = 0`:
    (q = 0 → μ = 0 → Evec 0 ^ 2 + Evec 1 ^ 2 + Evec 2 ^ 2 ≠ 0 → φR ≠ 0 → d_e = 0) := by
  -- Multiply Eq. R on the right by `(-σ) • e2` and simplify every term algebraically:
  have he3e2 : e3 * e2 = -(e2 * e3) := by rw [e3_mul_e2, e2_mul_e3]
  have he2e3e2 : e2 * (e3 * e2) = e3 := by rw [e3_mul_e2, mul_neg, e2_mul_e1, neg_neg]
  have hR_proj := congr_arg (fun x : Quat => x * ((-σ) • e2)) hEqR
  have h1 : (-(ℏ • (dtφR * e3))) * ((-σ) • e2) = -(ℏ • ((σ • majoranaConj dtφR) * e3)) := by
    simp only [majoranaConj, neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_assoc, he3e2, mul_neg, smul_neg, neg_neg]
    rw [← neg_smul]
    congr 1; ring
  have h2 : (α • ((ℏ * c) • DxφR + (m * c ^ 2) • (σ • majoranaConj φR))) * ((-σ) • e2) =
      α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR) := by
    have h2a : ((ℏ * c) • DxφR) * ((-σ) • e2) = -((ℏ * c) • (σ • majoranaConj DxφR)) := by
      simp only [majoranaConj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← neg_smul]
      congr 1; ring
    have h2b : ((m * c ^ 2) • (σ • majoranaConj φR)) * ((-σ) • e2) = (m * c ^ 2) • φR := by
      simp only [majoranaConj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc,
        e2_sq, mul_neg_one, smul_neg]
      rw [← neg_smul]
      congr 1
      linear_combination (m * c ^ 2) * hσ
    rw [Algebra.smul_mul_assoc, add_mul, h2a, h2b]
  have h3 : ((q * Φ) • φR) * ((-σ) • e2) = -((q * Φ) • (σ • majoranaConj φR)) := by
    simp only [majoranaConj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← neg_smul]
    congr 1; ring
  have h4 : (μ • (vecQuat Bvec * (σ • majoranaConj φR) * e3)) * ((-σ) • e2) =
      -(μ • (vecQuat Bvec * φR * e3)) := by
    simp only [majoranaConj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc,
      he2e3e2]
    rw [← neg_smul]
    congr 1
    linear_combination -μ * hσ
  have h5 : (d_e • (vecQuat Evec * (σ • majoranaConj φR))) * ((-σ) • e2) =
      d_e • (vecQuat Evec * φR) := by
    simp only [majoranaConj, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc,
      e2_sq, mul_neg, mul_one, smul_neg]
    rw [← neg_smul]
    congr 1
    linear_combination d_e * hσ
  have hR_sim :
      -(ℏ • ((σ • majoranaConj dtφR) * e3)) =
        α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR) -
        (q * Φ) • (σ • majoranaConj φR) - μ • (vecQuat Bvec * φR * e3) +
        d_e • (vecQuat Evec * φR) := by
    rw [← h1, hR_proj]
    simp only [add_mul, h2, h3, h4, h5]
    abel
  -- Subtract `hR_sim` from `hEqL`: gravity/kinetic/mass cancel identically, leaving `2 • X = 0`!
  have hobs :
      (q * Φ) • (σ • majoranaConj φR) + μ • (vecQuat Bvec * φR * e3) -
        d_e • (vecQuat Evec * φR) = 0 := by
    set A : Quat := α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR)
    set X : Quat := (q * Φ) • (σ • majoranaConj φR) + μ • (vecQuat Bvec * φR * e3) -
      d_e • (vecQuat Evec * φR)
    have hdiff : A + X = A - X := by
      have h0 := hEqL.symm.trans hR_sim
      calc A + X = α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR) +
            (q * Φ) • (σ • majoranaConj φR) + μ • (vecQuat Bvec * φR * e3) -
            d_e • (vecQuat Evec * φR) := by simp only [A, X]; abel
        _ = α • (-((ℏ * c) • (σ • majoranaConj DxφR)) + (m * c ^ 2) • φR) -
            (q * Φ) • (σ • majoranaConj φR) - μ • (vecQuat Bvec * φR * e3) +
            d_e • (vecQuat Evec * φR) := h0
        _ = A - X := by simp only [A, X]; abel
    have h2X : (2 : ℝ) • X = 0 := by
      rw [two_smul]
      have hsub := congr_arg (fun y => y - A) hdiff
      have hneg : X = -X := by
        calc X = (A + X) - A := by abel
          _ = (A - X) - A := hsub
          _ = -X := by abel
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
  refine ⟨hobs, ?_, ?_, ?_⟩
  · intro hμ hd hΦ hφ
    rw [hμ, hd, zero_smul, zero_smul, add_zero, sub_zero] at hobs
    have hnorm0 : qNormSq ((q * Φ) • (σ • majoranaConj φR)) = 0 := by
      rw [hobs]; simp [qNormSq]
    rw [qNormSq_smul, qNormSq_smul, hσ, one_mul, majoranaConj_normSq] at hnorm0
    have hφn : qNormSq φR ≠ 0 := mt (qNormSq_eq_zero_iff φR).mp hφ
    have hqΦ : (q * Φ) ^ 2 = 0 := (mul_eq_zero.mp hnorm0).resolve_right hφn
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hqΦ)).resolve_right hΦ
  · intro hq hd hB hφ
    rw [hq, hd, zero_mul, zero_smul, zero_smul, zero_add, sub_zero] at hobs
    have hnorm0 : qNormSq (μ • (vecQuat Bvec * φR * e3)) = 0 := by
      rw [hobs]; simp [qNormSq]
    have he3 : qNormSq e3 = 1 := by simp [qNormSq, e3]
    have hBn : qNormSq (vecQuat Bvec) = Bvec 0 ^ 2 + Bvec 1 ^ 2 + Bvec 2 ^ 2 := by
      simp [qNormSq, vecQuat]
    rw [qNormSq_smul, qNormSq_mul, qNormSq_mul, he3, mul_one, hBn] at hnorm0
    have hφn : qNormSq φR ≠ 0 := mt (qNormSq_eq_zero_iff φR).mp hφ
    have hprod : (Bvec 0 ^ 2 + Bvec 1 ^ 2 + Bvec 2 ^ 2) * qNormSq φR ≠ 0 := mul_ne_zero hB hφn
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm0).resolve_right hprod)
  · intro hq hμ hE hφ
    rw [hq, hμ, zero_mul, zero_smul, zero_smul, add_zero, zero_sub, neg_eq_zero] at hobs
    have hnorm0 : qNormSq (d_e • (vecQuat Evec * φR)) = 0 := by
      rw [hobs]; simp [qNormSq]
    have hEn : qNormSq (vecQuat Evec) = Evec 0 ^ 2 + Evec 1 ^ 2 + Evec 2 ^ 2 := by
      simp [qNormSq, vecQuat]
    rw [qNormSq_smul, qNormSq_mul, hEn] at hnorm0
    have hφn : qNormSq φR ≠ 0 := mt (qNormSq_eq_zero_iff φR).mp hφ
    have hprod : (Evec 0 ^ 2 + Evec 1 ^ 2 + Evec 2 ^ 2) * qNormSq φR ≠ 0 := mul_ne_zero hE hφn
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm0).resolve_right hprod)

/-! ### Part 4: Composite Binding-Energy Virial Equivalence (`m_g = m_i`) & `γ_PPN` Cancellation -/

/-- **Composite Binding-Energy Virial Equivalence (`m_g = m_i`) for General Homogeneous Potentials**:
For a composite bound state of constituent mass `M₀`, internal kinetic energy `T`, and homogeneous
potential energy `U ∝ rⁿ` in a static isotropic PPN metric (`α = 1 + Φ/c²`, `W = 1 - γ Φ/c²`):
- Rest energy scales as `α` (`1 + Φ/c²`);
- Kinetic energy scales as `α / W² = 1 + (1 + 2γ) Φ/c² + O(Φ²/c⁴)`;
- Homogeneous potential scales as `α Wⁿ = 1 + (1 - n γ) Φ/c² + O(Φ²/c⁴)`.
Therefore:
1. The 1PN active/passive gravitational mass is `M_g = M_i + γ (2T - nU) / c²`, where
   `M_i = M₀ + (T + U) / c²` is the composite inertial mass;
2. Whenever the virial theorem `2T = n U` holds, the `γ_PPN` spatial-curvature contribution
   cancels identically for ALL `γ ∈ ℝ`, yielding exact equivalence `M_g = M_i`;
3. For a Coulomb bound state (`n = -1`, `2T + U = 0`), `M_g = M_i = M₀ - T / c²`, and the
   composite Compton clock frequency shifts exactly as `ω_comp = M_i c² / ℏ = M₀ c² / ℏ + E_B / ℏ`.

*Scope note*: The operator/PDE dilation-commutator derivation of the virial relation
`2 T = n U` (from `⟨[H_int, D]⟩ = 0` on bound eigenstates) is external to this scalar algebraic
formalization and enters here as an explicit hypothesis. -/
theorem composite_virial_equivalence_general
    {M₀ T U n γ c ℏ : ℝ} (hc : c ≠ 0) (hℏ : ℏ ≠ 0) :
    let M_i := M₀ + (T + U) / c ^ 2
    let M_g := M₀ + ((1 + 2 * γ) * T + (1 - n * γ) * U) / c ^ 2
    (M_g = M_i + γ * (2 * T - n * U) / c ^ 2) ∧
    (2 * T = n * U → M_g = M_i) ∧
    (M_i * c ^ 2 / ℏ = M₀ * c ^ 2 / ℏ + (T + U) / ℏ) := by
  intro M_i M_g
  have hsplit : M_g = M_i + γ * (2 * T - n * U) / c ^ 2 := by
    simp only [M_g, M_i]
    field_simp [hc]
    ring
  refine ⟨hsplit, ?_, ?_⟩
  · intro hvir
    rw [hsplit, hvir, sub_self, mul_zero, zero_div, add_zero]
  · simp only [M_i]
    field_simp [hc, hℏ]

/-- Specialization to Coulomb-bound atoms (`n = -1`, `2T + U = 0`):
exact `γ_PPN` cancellation and `M_g = M_i = M₀ + E_B / c² = M₀ - T / c²`. -/
theorem composite_coulomb_virial_equivalence
    {M₀ T U γ c : ℝ} (hc : c ≠ 0) (hVir : 2 * T + U = 0) :
    let M_i := M₀ + (T + U) / c ^ 2
    let M_g := M₀ + ((1 + 2 * γ) * T + (1 + γ) * U) / c ^ 2
    M_g = M_i ∧ M_i = M₀ - T / c ^ 2 := by
  intro M_i M_g
  refine ⟨?_, ?_⟩
  · have h := (composite_virial_equivalence_general (M₀ := M₀) (T := T) (U := U)
      (n := -1) (γ := γ) (c := c) (ℏ := 1) hc one_ne_zero).2.1 (by linarith)
    simpa [M_g, M_i] using h
  · simp only [M_i]
    have hU : U = -2 * T := by linarith
    rw [hU]
    field_simp [hc]
    ring

/-- **Relativistic Dirac--Coulomb Virial Equivalence (`m_g = m_i`)**:
For a relativistic Dirac particle in a `1/r` Coulomb potential, the kinetic operator `c α·p` and
Coulomb energy `U` both scale as `α / W = 1 + (1 + γ) Φ/c² + O(Φ²/c⁴)`, while the scalar mass
expectation `E_mass = ⟨β m c²⟩` scales as `α = 1 + Φ/c²`. By the relativistic Dirac virial theorem
`K_Dirac + U = 0`, the `γ_PPN` term vanishes identically and `M_g = M_i = E_mass / c²`! -/
theorem composite_dirac_coulomb_virial_equivalence
    {E_mass K_Dirac U γ c : ℝ} (hc : c ≠ 0) (hVir : K_Dirac + U = 0) :
    let M_i := (E_mass + K_Dirac + U) / c ^ 2
    let M_g := (E_mass + (1 + γ) * (K_Dirac + U)) / c ^ 2
    M_g = M_i ∧ M_i = E_mass / c ^ 2 := by
  intro M_i M_g
  refine ⟨?_, ?_⟩
  · simp only [M_g, M_i, hVir]
    field_simp [hc]
    linarith
  · simp only [M_i]
    have : E_mass + K_Dirac + U = E_mass := by linarith
    rw [this]

end SGM.Particle

import SGM.Algebra.QuaternionSpinor
import SGM.Algebra.BimoduleOctonions
import SGM.Particle.ChiralRotor
import SGM.Particle.GordonAndCloud
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# All Four Fundamental Forces and the Definitive Standard Model Algebraic Audit
(`papers/sgm_particle.tex` — `thm:qcd_quaternionic`, `thm:qcd_confinement_trace`,
`thm:ew_bichiral`, `prop:chiral_forces_higgs`, `thm:four_force_unification`, `cor:four_spin_tower`,
`thm:anomaly_charge_quant`, `thm:cho_one_gen`, `thm:km_generations`, `thm:neutrino_beats`,
`prop:seesaw_neutrino`, `prop:strong_cp_edm`)

Formalizes the complete algebraic and representation-theoretic core of the Standard Model sector:
1. **QCD `SU(3)_c` Casimirs & Asymptotic Freedom (`thm:qcd_quaternionic`, `thm:qcd_confinement_trace`)**:
   - Explicit `3×3` complex Gell-Mann generators `T^A = (1/2) λ_A` (`A = 1..8`):
     orthonormality `Tr(T^A T^B) = (1/2) δ^{AB}`, fundamental quadratic Casimir `C_F = ∑_A (T^A)² = (4/3) I_3`,
     `SU(3)` Fierz identity `∑_A (T^A)_{ab} (T^A)_{cd} = (1/2)(δ_{ad} δ_{bc} - (1/3) δ_{ab} δ_{cd})`,
     and exact color-singlet pair Casimirs `⟨T_1 · T_2⟩_{q q̄} = -4/3` (mesons) and
     `⟨T_i · T_j⟩_{qqq} = -2/3` (baryons).
   - One-loop QCD beta coefficient `β₀(N_f) = 11 - (2/3) N_f`: asymptotic freedom `β₀ > 0 ↔ N_f < 33/2`.
2. **QCD Chromomagnetic Hyperfine Spin Casimirs & Parameter-Free Mass Ratio (`thm:qcd_quaternionic`(3))**:
   - Exact spin-1/2 pair Casimir splittings: meson `S = 1` vs `S = 0` gives `Δ(S_1 · S_2) = 1`
     (contact coefficient `+32π / 9`); baryon `S = 3/2` vs `S = 1/2` gives `Δ(∑ S_i · S_j) = 3/2`
     (contact coefficient `+8π / 3`).
   - Direct derivation of the De Rújula–Georgi–Glashow baryon splitting ratio
     `(Σ* - Σ) / (Δ - N) = m_u / m_s` from the 3-quark color-hyperfine Hamiltonian.
3. **Von Laue Stability & Trace-Anomaly Gravitational Equivalence (`thm:qcd_confinement_trace`(2)–(3))**:
   - Under von Laue stability `∑_{i=1}^3 T_{ii} = 0`, the relativistic trace sum rule gives
     `T_{00} = -T^μ_μ`, AND the weak-field PPN metric perturbation coupling
     `ΔH_g(γ_PPN) = (Φ_g / c²) T_{00} + γ_PPN (Φ_g / c²) ∑_i T_{ii}` cancels `γ_PPN` identically,
     proving `M_g = M_i = m_p` for QCD trace-anomaly + kinetic + gluon + Higgs mass!
4. **Electroweak `SU(2)_L × U(1)_Y` Higgs Mass Matrix, Custodial `ρ₀ = 1`, & APV (`thm:ew_bichiral`)**:
   - Explicit `2×2` neutral gauge boson mass-squared matrix `(v² / (4 c⁴)) [[g², -g g'], [-g g', g'²]]`:
     exact Weinberg orthogonal diagonalization yielding `M_Z² = (g² + g'²) v² / (4 c⁴)` and
     exact massless photon `M_γ² = 0`.
   - Exact tree-level custodial relation `ρ₀ = M_W² / (M_Z² cos²θ_W) = 1`, unified coupling
     `e = g sinθ_W = g' cosθ_W`, and tree-level weak nuclear charge `Q_W^tree = Z(1 - 4 sin²θ_W) - N`.
5. **Chiral Gauge Anomaly Cancellation & Unique Charge Quantization (`thm:anomaly_charge_quant`)**:
   - Exact cubic anomaly factorization `𝒜_{YYY} = -6 N_c Y_Q (Δ - N_c Y_Q)(Δ + N_c Y_Q)`.
   - Uniqueness theorem for the minimal 15-state generation (without Yukawa inputs): fixes every
     hypercharge and electric charge (`Q_u = +2/3, Q_d = -1/3, Q_ν = 0, Q_e = -1, Q_p = +1, Q_n = 0`),
     plus Witten's `SU(2)_L` global anomaly evenness `Even (N_c + 1) ↔ Odd N_c` (`3 + 1 = 4`).
   - **16-state `ν_R` Majorana neutrality collapse**: adjoining `ν_R` with Dirac Yukawas satisfies
     all 4 local anomaly equations identically for ANY `B - L` shift `t = Y_ν`, where `𝒜_{22Y} = 0`
     already forces `Q_p + Q_e = 0` identically while Majorana neutrality `Y_ν = 0` specifically
     enforces `Q_n = 0 ∧ Q_ν = 0` (neutron, neutrino, and heavy-atom neutrality)!
6. **Type-I Seesaw Mass Matrix (`prop:seesaw_neutrino`)**:
   - Exact determinant `det ℳ_ν = -m_D²`, trace `tr ℳ_ν = M_R`, characteristic roots `m_±`,
     product `m_+ m_- = -m_D²`, and strict seesaw suppression `|m_-| < m_D² / M_R`.
7. **Exact `Cl(6)` Witt Ladder Algebra, Explicit 8 `SU(3)_c` Generators, and 16-State Chiral
   Electroweak Action on the Canonical Fano Triples (`thm:cho_one_gen`, `tab:cho_generation`)**:
   - Built directly on `SGM.Algebra.Oct` and `SGM.Algebra.Oct.oct_clifford_anticomm`:
     verifies `(6,1),(2,5),(3,4) → +e₇`, `L₁ L₂ L₃ L₄ L₅ L₆ = +L₇`, exact fermionic CAR
     `{α_j, α_k} = 0`, `{α_j†, α_k†} = 0`, `{α_j, α_k†} = δ_{jk}`, all 8 explicit Gell-Mann
     operators `su3Gen A = ∑_{j,k} (T^A)_{jk} α_j† α_k` with `∑_A (T^A)² = (2/3) N (3 - N)`
     proved identically on `OctC`, and the full 16-state `S₁₆ = S ⊕ S̄` chiral
     `SU(3)_c × SU(2)_L × U(1)_Y` action with exact commutators, `su(2)` Lie brackets,
     Gell-Mann--Nishijima `Q = T_L^3 + Y`, `Tr(T_L^3²)/Tr(Q²) = 3/8`, and all 4 local anomalies!
-/

namespace SGM.Particle

open SGM.Algebra

/-! ### Part 1: Explicit `SU(3)_c` Gell-Mann Generators, Casimirs & Asymptotic Freedom (`thm:qcd_quaternionic`, `thm:qcd_confinement_trace`) -/

/-- Explicit `3×3` complex Gell-Mann generators `T^A = (1/2) λ_A` (`A : Fin 8`) for `SU(3)_c`. -/
noncomputable def gellMannT (A : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match A with
  | 0 => !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0]
  | 1 => !![0, -Complex.I / 2, 0; Complex.I / 2, 0, 0; 0, 0, 0]
  | 2 => !![1 / 2, 0, 0; 0, -(1 / 2), 0; 0, 0, 0]
  | 3 => !![0, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 0]
  | 4 => !![0, 0, -Complex.I / 2; 0, 0, 0; Complex.I / 2, 0, 0]
  | 5 => !![0, 0, 0; 0, 0, 1 / 2; 0, 1 / 2, 0]
  | 6 => !![0, 0, 0; 0, 0, -Complex.I / 2; 0, Complex.I / 2, 0]
  | 7 =>
    let s : ℂ := ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ)
    !![s, 0, 0; 0, s, 0; 0, 0, -2 * s]

private lemma gellMann_sqrt3_inv_sq :
    ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 3 : ℂ) := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [inv_pow, h3]
  norm_num

private lemma gellMann_fierz_a0 (b c d : Fin 3) :
    (∑ A : Fin 8, gellMannT A 0 b * gellMannT A c d) =
      (1 / 2 : ℂ) * ((if (0 : Fin 3) = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) -
        (1 / 3 : ℂ) * (if (0 : Fin 3) = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0)) := by
  have hs2 := gellMann_sqrt3_inv_sq
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_eight, gellMannT] <;> ring_nf <;> norm_num [Complex.I_sq, hs2]

private lemma gellMann_fierz_a1 (b c d : Fin 3) :
    (∑ A : Fin 8, gellMannT A 1 b * gellMannT A c d) =
      (1 / 2 : ℂ) * ((if (1 : Fin 3) = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) -
        (1 / 3 : ℂ) * (if (1 : Fin 3) = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0)) := by
  have hs2 := gellMann_sqrt3_inv_sq
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_eight, gellMannT] <;> ring_nf <;> norm_num [Complex.I_sq, hs2]

private lemma gellMann_fierz_a2 (b c d : Fin 3) :
    (∑ A : Fin 8, gellMannT A 2 b * gellMannT A c d) =
      (1 / 2 : ℂ) * ((if (2 : Fin 3) = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) -
        (1 / 3 : ℂ) * (if (2 : Fin 3) = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0)) := by
  have hs2 := gellMann_sqrt3_inv_sq
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_eight, gellMannT] <;> ring_nf <;> norm_num [Complex.I_sq, hs2]

private lemma gellMann_fierz_entry (a b c d : Fin 3) :
    (∑ A : Fin 8, gellMannT A a b * gellMannT A c d) =
      (1 / 2 : ℂ) * ((if a = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) -
        (1 / 3 : ℂ) * (if a = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0)) := by
  fin_cases a
  · exact gellMann_fierz_a0 b c d
  · exact gellMann_fierz_a1 b c d
  · exact gellMann_fierz_a2 b c d

private lemma gellMann_trace_orth (A B : Fin 8) :
    (gellMannT A * gellMannT B).trace = if A = B then (1 / 2 : ℂ) else 0 := by
  have hs2 := gellMann_sqrt3_inv_sq
  fin_cases A <;> fin_cases B <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, gellMannT] <;>
    ring_nf <;> norm_num [Complex.I_sq, hs2]

/-- **`SU(3)_c` Fundamental Casimir, Orthonormality, Fierz Completeness, and Color-Singlet
Pair Casimirs (`thm:qcd_quaternionic`)**:
From the explicit `3×3` Gell-Mann generators `T^A = (1/2) λ_A`:
1. Exact normalization `Tr(T^A T^B) = (1/2) δ^{AB}` for all `A, B ∈ Fin 8`;
2. Exact `SU(3)` Fierz identity `∑_A (T^A)_{ab} (T^A)_{cd} = (1/2)(δ_{ad} δ_{bc} - (1/3) δ_{ab} δ_{cd})`;
3. Exact fundamental Casimir `∑_A (T^A)² = (4/3) • I_3` (`C_F = 4/3`);
4. Exact color-singlet pair Casimirs:
   - Meson `q q̄` (`(T_1 + T_2)² = 0`): `T_1 · T_2 = -C_F = -4/3`;
   - Baryon `qqq` (`(T_1 + T_2 + T_3)² = 0`, equal pairs): `T_i · T_j = -(1/2) C_F = -2/3`! -/
theorem qcd_color_singlet_casimirs :
    (∀ A B : Fin 8, (gellMannT A * gellMannT B).trace = if A = B then (1 / 2 : ℂ) else 0) ∧
    (∀ a b c d : Fin 3,
      (∑ A : Fin 8, gellMannT A a b * gellMannT A c d) =
        (1 / 2 : ℂ) * ((if a = d then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) -
          (1 / 3 : ℂ) * (if a = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0))) ∧
    ((∑ A : Fin 8, gellMannT A * gellMannT A) = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∀ t12 : ℝ, (4 / 3 : ℝ) + (4 / 3 : ℝ) + 2 * t12 = 0 ↔ t12 = -(4 / 3 : ℝ)) ∧
    (∀ tpair : ℝ, 3 * (4 / 3 : ℝ) + 2 * (3 * tpair) = 0 ↔ tpair = -(2 / 3 : ℝ)) := by
  refine ⟨gellMann_trace_orth, gellMann_fierz_entry, ?_, ?_, ?_⟩
  · ext a d
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 3,
        (∑ A : Fin 8, gellMannT A a b * gellMannT A b d) =
          (1 / 2 : ℂ) * ((if a = d then (1 : ℂ) else 0) -
            (1 / 3 : ℂ) * (if a = b then (1 : ℂ) else 0) * (if b = d then (1 : ℂ) else 0)) := by
      intro b
      simpa using gellMann_fierz_entry a b b d
    simp only [hinner]
    fin_cases a <;> fin_cases d <;> simp [Fin.sum_univ_three] <;> norm_num
  · intro t12; constructor <;> intro h <;> linarith
  · intro tpair; constructor <;> intro h <;> linarith

/-- **One-Loop QCD Asymptotic Freedom (`thm:qcd_confinement_trace`(1))**:
The 1-loop `SU(3)_c` beta-function coefficient `β₀(N_f) = 11 - (2/3) N_f` is positive
(asymptotically free) if and only if `N_f < 33/2`, with `β₀(3) = 9`, `β₀(6) = 7`,
`β₀(16) = 1/3 > 0`, and `β₀(17) = -1/3 < 0`. -/
theorem qcd_beta0_asymptotic_freedom (Nf : ℝ) :
    let β0 := fun n : ℝ => (11 : ℝ) - (2 / 3 : ℝ) * n
    (0 < β0 Nf ↔ Nf < 33 / 2) ∧
    (β0 3 = 9) ∧
    (β0 6 = 7) ∧
    (0 < β0 16) ∧
    (β0 17 < 0) := by
  intro β0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> dsimp only [β0] at * <;> linarith
  · dsimp only [β0]; norm_num
  · dsimp only [β0]; norm_num
  · dsimp only [β0]; norm_num
  · dsimp only [β0]; norm_num

/-! ### Part 2: QCD Hyperfine Spin Casimirs & Parameter-Free Baryon Mass Ratio (`thm:qcd_quaternionic`(3)) -/

/-- **QCD Chromomagnetic Hyperfine Spin Casimirs, Contact Coefficients & Parameter-Free Baryon
Ratio (`thm:qcd_quaternionic`(3))**:
1. Meson `q q̄` spin Casimir `S₁ · S₂ = (1/2)(S(S+1) - 3/2)`: `-3/4` (`S=0`), `+1/4` (`S=1`),
   splitting `Δ = 1`, contact coefficient `-(8π/3)(-4/3)(1) = +32π/9`;
2. Baryon `qqq` total spin Casimir `∑_{i<j} S_i · S_j = (1/2)(S(S+1) - 9/4)`: `-3/4` (`S=1/2`),
   `+3/4` (`S=3/2`), splitting `Δ = 3/2`, contact coefficient `-(8π/3)(-2/3)(3/2) = +8π/3`;
3. For the 3-quark color-hyperfine Hamiltonian `H_hyp(S₁₂, S_tot; m₁, m₃) = K (S₁₂/m₁² + (S_tot - S₁₂)/(m₁ m₃))`,
   the `(Σ* - Σ) / (Δ - N)` splitting ratio cancels `K` identically and equals `m_u / m_s`! -/
theorem qcd_hyperfine_spin_casimirs_and_ratio
    {K m_u m_s : ℝ} (hK : K ≠ 0) (hmu : m_u ≠ 0) (hms : m_s ≠ 0) :
    let s12 := fun S : ℝ => (1 / 2 : ℝ) * (S * (S + 1) - 3 / 2)
    let s123 := fun S : ℝ => (1 / 2 : ℝ) * (S * (S + 1) - 9 / 4)
    let H_baryon := fun (S_ud S_tot m1 m3 : ℝ) =>
      K * (S_ud / m1 ^ 2 + (S_tot - S_ud) / (m1 * m3))
    -- (1) Meson spin splitting and contact coefficient `+32π/9`:
    (s12 0 = -(3 / 4 : ℝ)) ∧
    (s12 1 = 1 / 4) ∧
    (s12 1 - s12 0 = 1) ∧
    (-(8 * Real.pi / 3) * (-(4 / 3 : ℝ)) * (s12 1 - s12 0) = 32 * Real.pi / 9) ∧
    -- (2) Baryon spin splitting and contact coefficient `+8π/3`:
    (s123 (1 / 2) = -(3 / 4 : ℝ)) ∧
    (s123 (3 / 2) = 3 / 4) ∧
    (s123 (3 / 2) - s123 (1 / 2) = 3 / 2) ∧
    (-(8 * Real.pi / 3) * (-(2 / 3 : ℝ)) * (s123 (3 / 2) - s123 (1 / 2)) = 8 * Real.pi / 3) ∧
    -- (3) Parameter-free baryon ratio `(Σ* - Σ) / (Δ - N) = m_u / m_s`:
    ((H_baryon (1 / 4) (s123 (3 / 2)) m_u m_s - H_baryon (1 / 4) (s123 (1 / 2)) m_u m_s) /
     (H_baryon (1 / 4) (s123 (3 / 2)) m_u m_u - H_baryon (1 / 4) (s123 (1 / 2)) m_u m_u) =
      m_u / m_s) := by
  intro s12 s123 H_baryon
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s12]; norm_num
  · simp [s12]; norm_num
  · simp [s12]; norm_num
  · simp [s12]; ring
  · simp [s123]; norm_num
  · simp [s123]; norm_num
  · simp [s123]; norm_num
  · simp [s123]; ring
  · simp only [H_baryon, s123]
    field_simp [hK, hmu, hms]
    ring

/-! ### Part 3: Von Laue Stability & QCD Trace-Anomaly Gravitational Equivalence (`thm:qcd_confinement_trace`) -/

/-- **Von Laue Stability & Exact Gravitational Equivalence of QCD Trace-Anomaly Mass
(`thm:qcd_confinement_trace`(2)–(3))**:
For any stationary localized hadron with integrated rest energy `T00 = ∫ ⟨T^{00}⟩ d³x` and
integrated spatial stresses `Tii : Fin 3 → ℝ` (`T_trace = -T00 + ∑_i Tii i` in `(-,+,+,+)`),
coupled to a weak static PPN metric (`h_{00} = -2 Φ_g / c²`, `h_{ij} = -2 γ_PPN (Φ_g / c²) δ_{ij}`,
`c ≠ 0`):
Under von Laue's static equilibrium condition `∑_i Tii i = 0`:
1. Exact relativistic trace sum rule: `T00 = -T_trace`;
2. Exact gravitational potential energy: `ΔH_g(γ_PPN) = (Φ_g / c²) T00 = (T00 / c²) Φ_g` (exact
   `M_g = M_i` for the entire kinetic + gluon + quark-mass + trace-anomaly rest mass);
3. Complete independence of `γ_PPN`: `ΔH_g(γ₁) = ΔH_g(γ₂)` for all `γ₁, γ₂ : ℝ`!

*Scope note*: The PDE/divergence-theorem derivation of `∑_i ∫ T_{ii} d³x = 0` from static
stress conservation `∂_j T^{ij} = 0` and rapid spatial falloff is outside this scalar-algebra
formalization and enters as the hypothesis `hLaue`. -/
theorem laue_trace_anomaly_grav_equivalence
    {Φ_g c T00 γ₁ γ₂ : ℝ} (hc : c ≠ 0) (Tii : Fin 3 → ℝ) (hLaue : (∑ i : Fin 3, Tii i) = 0) :
    let T_trace := -T00 + ∑ i : Fin 3, Tii i
    let ΔH_g := fun γ : ℝ =>
      -(1 / 2 : ℝ) * ((-2 * Φ_g / c ^ 2) * T00 + ∑ i : Fin 3, (-2 * γ * Φ_g / c ^ 2) * Tii i)
    (T00 = -T_trace) ∧
    (ΔH_g γ₁ = (Φ_g / c ^ 2) * T00) ∧
    (ΔH_g γ₁ = (T00 / c ^ 2) * Φ_g) ∧
    (ΔH_g γ₁ = ΔH_g γ₂) := by
  have _hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  intro T_trace ΔH_g
  have hΔ : ∀ γ : ℝ, ΔH_g γ = (Φ_g / c ^ 2) * T00 := by
    intro γ
    simp only [ΔH_g]
    have hsum : (∑ i : Fin 3, (-2 * γ * Φ_g / c ^ 2) * Tii i) = 0 := by
      rw [← Finset.mul_sum, hLaue, mul_zero]
    rw [hsum, add_zero]
    ring
  refine ⟨?_, hΔ γ₁, ?_, ?_⟩
  · simp only [T_trace, hLaue, add_zero, neg_neg]
  · rw [hΔ γ₁]; ring
  · rw [hΔ γ₁, hΔ γ₂]

/-! ### Part 4: Electroweak Higgs Mass Matrix, Custodial `ρ₀ = 1` & Weak Nuclear Charge (`thm:ew_bichiral`) -/

/-- **Electroweak `SU(2)_L × U(1)_Y` Higgs Symmetry Breaking, Photon Masslessness & Custodial
`ρ₀ = 1` (`thm:ew_bichiral`(2)–(3))**:
For electroweak gauge couplings `g > 0, g' > 0`, Higgs VEV `v > 0`, and speed of light `c > 0`:
1. The Weinberg mixing angle (`cosθ = g / √(g² + g'²)`, `sinθ = g' / √(g² + g'²)`) is orthogonal
   (`cosθ² + sinθ² = 1`, `R_W * R_Wᵀ = I_2`);
2. Rotating the explicit `2×2` neutral mass-squared matrix `(v² / (4 c⁴)) [[g², -g g'], [-g g', g'²]]`
   by `R_W = [[cosθ, -sinθ], [sinθ, cosθ]]` diagonalizes it identically to `diag(M_Z², 0)` —
   fixing `M_Z = √(g² + g'²) v / (2 c²)` AND exact massless photon `M_γ² = 0`!
3. With `M_W = g v / (2 c²)`, the tree-level custodial parameter equals `ρ₀ = M_W² / (M_Z² cos²θ) = 1`;
4. Unified electric charge `e = g sinθ = g' cosθ = g g' / √(g² + g'²)`;
5. Tree-level weak nuclear charge `Q_W^tree(Z, N, sin²θ) = Z (1 - 4 sin²θ) - N` reduces to pure
   neutron coupling `-N` at `sin²θ = 1/4`. -/
theorem electroweak_higgs_mass_matrix_and_rho
    {g g' v c Z N : ℝ} (hg : 0 < g) (hg' : 0 < g') (hv : 0 < v) (hc : 0 < c) :
    let s := Real.sqrt (g ^ 2 + g' ^ 2)
    let cosθ := g / s
    let sinθ := g' / s
    let M_W := g * v / (2 * c ^ 2)
    let M_Z := s * v / (2 * c ^ 2)
    let M2_neutral : Matrix (Fin 2) (Fin 2) ℝ :=
      (v ^ 2 / (4 * c ^ 4)) • !![g ^ 2, -(g * g'); -(g * g'), g' ^ 2]
    let R_W : Matrix (Fin 2) (Fin 2) ℝ := !![cosθ, -sinθ; sinθ, cosθ]
    let Q_W := fun s2 : ℝ => Z * (1 - 4 * s2) - N
    (cosθ ^ 2 + sinθ ^ 2 = 1) ∧
    (R_W * R_W.transpose = 1) ∧
    (R_W * M2_neutral * R_W.transpose = !![M_Z ^ 2, 0; 0, 0]) ∧
    (M_W ^ 2 / (M_Z ^ 2 * cosθ ^ 2) = 1) ∧
    (g * sinθ = g' * cosθ) ∧
    (g * sinθ = g * g' / s) ∧
    (Q_W (1 / 4) = -N) := by
  intro s cosθ sinθ M_W M_Z M2_neutral R_W Q_W
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs0 : s ≠ 0 := ne_of_gt hs_pos
  have hs2 : s ^ 2 = g ^ 2 + g' ^ 2 := Real.sq_sqrt (by positivity)
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hc0 : c ≠ 0 := ne_of_gt hc
  have htrig : cosθ ^ 2 + sinθ ^ 2 = 1 := by
    simp only [cosθ, sinθ]
    rw [div_pow, div_pow, ← add_div, ← hs2, div_self (pow_ne_zero 2 hs0)]
  refine ⟨htrig, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R_W, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination htrig
    · ring
    · ring
    · linear_combination htrig
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [R_W, M2_neutral, M_Z, cosθ, sinθ, Matrix.mul_apply, Fin.sum_univ_two];
       field_simp [hs0, hc0])
    · ring_nf
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      ring
    · ring
    · ring
    · ring
  · simp only [M_W, M_Z, cosθ]
    field_simp [hg0, hs0, hv0, hc0]
  · simp only [cosθ, sinθ]; field_simp [hs0]
  · simp only [sinθ]; field_simp [hs0]
  · simp only [Q_W]; ring

/-! ### Part 5: Chiral Gauge Anomaly Cancellation & Unique Charge Quantization (`thm:anomaly_charge_quant`) -/

/-- **Exact Cubic Hypercharge Anomaly Factorization (`thm:anomaly_charge_quant`(1))**:
Eliminating `Y_u = Y_Q + Δ`, `Y_d = Y_Q - Δ`, `Y_L = -N_c Y_Q`, and `Y_e = -2 N_c Y_Q` satisfies
`𝒜_{33Y} = 𝒜_{22Y} = 𝒜_{grav,Y} = 0` identically and factors the cubic `[U(1)_Y]³` anomaly as
`𝒜_{YYY} = -6 N_c Y_Q (Δ - N_c Y_Q) (Δ + N_c Y_Q)`. -/
theorem sm_anomaly_cubic_factorization (Nc YQ Δ : ℝ) :
    let Yu := YQ + Δ
    let Yd := YQ - Δ
    let YL := -Nc * YQ
    let Ye := -2 * Nc * YQ
    (2 * YQ - Yu - Yd = 0) ∧
    (Nc * YQ + YL = 0) ∧
    (Nc * (2 * YQ - Yu - Yd) + 2 * YL - Ye = 0) ∧
    (Nc * (2 * YQ ^ 3 - Yu ^ 3 - Yd ^ 3) + 2 * YL ^ 3 - Ye ^ 3 =
      -6 * Nc * YQ * (Δ - Nc * YQ) * (Δ + Nc * YQ)) := by
  intro Yu Yd YL Ye
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Unique Algebraic Charge Quantization from Minimal 15-State Anomaly Cancellation & Witten
Global `SU(2)_L` Anomaly Evenness (`thm:anomaly_charge_quant`(1)–(2))**:
1. For general `N_c ≠ 0` and `Y_Q ≠ 0`, cancellation of the four local triangle anomalies uniquely
   fixes `Y_L = -N_c Y_Q`, `Y_e = -2 N_c Y_Q`, and `Y_u - Y_Q = ±N_c Y_Q`, `Y_d - Y_Q = ∓N_c Y_Q`;
2. With labeling `Y_d < Y_u` (`N_c > 0, Y_Q > 0`) and normalization `Y_Q = 1 / (2 N_c)`:
   - At general `N_c`: `Y_u = (N_c + 1)/(2 N_c)`, `Y_d = (1 - N_c)/(2 N_c)`, `Y_L = -1/2`, `Y_e = -1`;
   - At `N_c = 3`: exact SM hypercharges & electric charges `Q_u = +2/3`, `Q_d = -1/3`, `Q_ν = 0`,
     `Q_e = -1`, exact proton charge `Q_p = 2 Q_u + Q_d = +1 = -Q_e` (atomic neutrality!), and
     exact neutron charge `Q_n = Q_u + 2 Q_d = 0`;
3. Witten's global `SU(2)_L` anomaly check: `Even (3 + 1)` and `∀ n : ℕ, Even (n + 1) ↔ Odd n`. -/
theorem sm_anomaly_charge_quantization
    {Nc YQ Yu Yd YL Ye : ℝ}
    (h33 : 2 * YQ - Yu - Yd = 0)
    (h22 : Nc * YQ + YL = 0)
    (hgrav : Nc * (2 * YQ - Yu - Yd) + 2 * YL - Ye = 0)
    (hYYY : Nc * (2 * YQ ^ 3 - Yu ^ 3 - Yd ^ 3) + 2 * YL ^ 3 - Ye ^ 3 = 0)
    (hNc : Nc ≠ 0) (hYQ : YQ ≠ 0) :
    (YL = -Nc * YQ ∧ Ye = -2 * Nc * YQ ∧
      ((Yu = (1 + Nc) * YQ ∧ Yd = (1 - Nc) * YQ) ∨
       (Yu = (1 - Nc) * YQ ∧ Yd = (1 + Nc) * YQ))) ∧
    (0 < Nc → 0 < YQ → Yd < Yu → YQ = 1 / (2 * Nc) →
      Yu = (Nc + 1) / (2 * Nc) ∧ Yd = (1 - Nc) / (2 * Nc) ∧
      YL = -(1 / 2 : ℝ) ∧ Ye = -1) ∧
    (Nc = 3 → Yd < Yu → YQ = 1 / 6 →
      let Qu := (1 / 2 : ℝ) + YQ
      let Qd := -(1 / 2 : ℝ) + YQ
      let Qν := (1 / 2 : ℝ) + YL
      let Qe := -(1 / 2 : ℝ) + YL
      Yu = 2 / 3 ∧ Yd = -(1 / 3 : ℝ) ∧ YL = -(1 / 2 : ℝ) ∧ Ye = -1 ∧
      Qu = 2 / 3 ∧ Qu = Yu ∧ Qd = -(1 / 3 : ℝ) ∧ Qd = Yd ∧
      Qν = 0 ∧ Qe = -1 ∧ Qe = Ye ∧
      2 * Qu + Qd = 1 ∧ 2 * Qu + Qd = -Qe ∧ Qu + 2 * Qd = 0) ∧
    (Even (3 + 1 : ℕ) ∧ ∀ n : ℕ, Even (n + 1) ↔ Odd n) := by
  have hYL : YL = -Nc * YQ := by linarith
  have hYe : Ye = -2 * Nc * YQ := by rw [h33, mul_zero, zero_add] at hgrav; linarith
  let Δ : ℝ := Yu - YQ
  have hYu : Yu = YQ + Δ := by dsimp only [Δ]; ring
  have hYd : Yd = YQ - Δ := by dsimp only [Δ]; linarith
  have hfac : -6 * Nc * YQ * (Δ - Nc * YQ) * (Δ + Nc * YQ) = 0 := by
    have h := (sm_anomaly_cubic_factorization Nc YQ Δ).2.2.2
    rw [← hYu, ← hYd, ← hYL, ← hYe] at h
    linarith
  have hΔ : Δ = Nc * YQ ∨ Δ = -(Nc * YQ) := by
    have hprod : (Δ - Nc * YQ) * (Δ + Nc * YQ) = 0 := by
      have hcoef : -6 * Nc * YQ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hNc) hYQ
      have hre : (-6 * Nc * YQ) * ((Δ - Nc * YQ) * (Δ + Nc * YQ)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hre).resolve_left hcoef
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left; linarith
    · right; linarith
  have hbranch : (Yu = (1 + Nc) * YQ ∧ Yd = (1 - Nc) * YQ) ∨
      (Yu = (1 - Nc) * YQ ∧ Yd = (1 + Nc) * YQ) := by
    rcases hΔ with h1 | h2
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  refine ⟨⟨hYL, hYe, hbranch⟩, ?_, ?_, ?_⟩
  · intro hNc_pos hYQ_pos hord hnorm
    have hpos_branch : Yu = (1 + Nc) * YQ ∧ Yd = (1 - Nc) * YQ := by
      rcases hbranch with h1 | h2
      · exact h1
      · exfalso
        have : 0 < Nc * YQ := mul_pos hNc_pos hYQ_pos
        linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpos_branch.1, hnorm]; field_simp [hNc]; ring
    · rw [hpos_branch.2, hnorm]; field_simp [hNc]
    · rw [hYL, hnorm]; field_simp [hNc]
    · rw [hYe, hnorm]; field_simp [hNc]
  · intro hNc3 hord hYQ6
    have hpos_branch : Yu = (1 + Nc) * YQ ∧ Yd = (1 - Nc) * YQ := by
      rcases hbranch with h1 | h2
      · exact h1
      · exfalso
        rw [hNc3, hYQ6] at h2
        linarith
    intro Qu Qd Qν Qe
    have hYu3 : Yu = 2 / 3 := by rw [hpos_branch.1, hNc3, hYQ6]; norm_num
    have hYd3 : Yd = -(1 / 3 : ℝ) := by rw [hpos_branch.2, hNc3, hYQ6]; norm_num
    have hYL3 : YL = -(1 / 2 : ℝ) := by rw [hYL, hNc3, hYQ6]; norm_num
    have hYe3 : Ye = -1 := by rw [hYe, hNc3, hYQ6]; norm_num
    refine ⟨hYu3, hYd3, hYL3, hYe3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [Qu, Qd, Qν, Qe] <;> linarith
  · refine ⟨⟨2, by norm_num⟩, fun n => ?_⟩
    exact Nat.even_add_one.trans (by simp [Nat.not_even_iff_odd])

/-- **16-State `ν_R` Extension & SGM Majorana Neutrality Collapse of the `B - L` Shift
(`thm:anomaly_charge_quant`(3), linking `thm:majorana_taxonomy`)**:
1. Adjoining a right-handed neutrino `ν_R` (`Y_ν`) with universal Dirac Yukawa Higgs hypercharge
   `Y_H` (`Y_u = Y_Q + Y_H`, `Y_d = Y_Q - Y_H`, `Y_L = -N_c Y_Q`, `Y_e = Y_L - Y_H`, `Y_ν = Y_L + Y_H`)
   satisfies ALL FOUR 16-state local anomaly equations identically for EVERY `(N_c, Y_Q, Y_H)`,
   leaving the `B - L` shift `Y_ν = Y_H - N_c Y_Q = Y_u - (N_c + 1) Y_Q` unconstrained;
2. Imposing SGM's single-quaternion Majorana neutrality condition `Y_ν = 0` (`thm:majorana_taxonomy`,
   `majorana_forbids_u1_charge`) uniquely forces `Y_H = N_c Y_Q`, collapsing the `B - L` family
   back to exact charge quantization `Y_u = (N_c + 1) Y_Q`, `Y_d = (1 - N_c) Y_Q`, `Y_e = -2 N_c Y_Q`! -/
theorem sm_16state_majorana_fixes_charge_quantization (Nc YQ YH : ℝ) :
    let Yu := YQ + YH
    let Yd := YQ - YH
    let YL := -Nc * YQ
    let Ye := YL - YH
    let Yν := YL + YH
    (2 * YQ - Yu - Yd = 0) ∧
    (Nc * YQ + YL = 0) ∧
    (Nc * (2 * YQ - Yu - Yd) + 2 * YL - Ye - Yν = 0) ∧
    (Nc * (2 * YQ ^ 3 - Yu ^ 3 - Yd ^ 3) + 2 * YL ^ 3 - Ye ^ 3 - Yν ^ 3 = 0) ∧
    (Yν = Yu - (Nc + 1) * YQ) ∧
    (Yν = 0 ↔ YH = Nc * YQ) ∧
    (Yν = 0 → Yu = (Nc + 1) * YQ ∧ Yd = (1 - Nc) * YQ ∧ Ye = -2 * Nc * YQ) := by
  intro Yu Yd YL Ye Yν
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
  · constructor <;> intro h <;> dsimp only [Yν, YL] at * <;> linarith
  · intro h0
    have hYH : YH = Nc * YQ := by dsimp only [Yν, YL] at h0; linarith
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [Yu, Yd, Ye, YL] <;> linarith

/-- **Exact Separation Between `𝒜_{22Y} = 0` Hydrogen Neutrality and Majorana `Y_{ν_R} = 0`
Neutron/Neutrino/Heavy-Atom Neutrality (`thm:anomaly_charge_quant`(3))**:
In the 16-state `N_c = 3` generation with standard electroweak normalization `Y_H = 1/2` and
arbitrary right-handed neutrino hypercharge `t = Y_{ν_R}` (`Y_L = t - 1/2`, `Y_Q = 1/6 - t/3`,
`Y_u = 2/3 - t/3`, `Y_d = -1/3 - t/3`, `Y_e = t - 1`):
1. All four local anomaly equations vanish identically for EVERY `t ∈ ℝ`, and `𝒜_{22Y} = 0`
   already forces exact hydrogen neutrality `Q_p + Q_e = 0` identically for ALL `t ∈ ℝ`;
2. By contrast, `Q_n = -t`, `Q_ν = t`, and heavy-atom charge `Z Q_p + N Q_n + Z Q_e = -N t`;
3. Imposing Majorana neutrality `t = Y_{ν_R} = 0` is strictly equivalent to `Q_n = 0 ∧ Q_ν = 0`
   (and for any `N ≠ 0`, equivalent to heavy-atom neutrality `Z Q_p + N Q_n + Z Q_e = 0`) and
   uniquely pins `Q_u = 2/3`, `Q_d = -1/3`, `Q_e = -1`, `Q_p = 1`! -/
theorem sm_16state_b_minus_l_neutrality_split (t Z N : ℝ) :
    let YQ := (1 / 6 : ℝ) - t / 3
    let YL := -(1 / 2 : ℝ) + t
    let Yu := YQ + 1 / 2
    let Yd := YQ - 1 / 2
    let Ye := YL - 1 / 2
    let Yν := YL + 1 / 2
    let Qu := (1 / 2 : ℝ) + YQ
    let Qd := -(1 / 2 : ℝ) + YQ
    let Qν := (1 / 2 : ℝ) + YL
    let Qe := -(1 / 2 : ℝ) + YL
    let Qp := 2 * Qu + Qd
    let Qn := Qu + 2 * Qd
    -- (1) All 4 local anomalies vanish identically & `𝒜_{22Y} = 0` forces `Q_p + Q_e = 0` for all `t`:
    (2 * YQ - Yu - Yd = 0 ∧
     3 * YQ + YL = 0 ∧
     3 * (2 * YQ - Yu - Yd) + 2 * YL - Ye - Yν = 0 ∧
     3 * (2 * YQ ^ 3 - Yu ^ 3 - Yd ^ 3) + 2 * YL ^ 3 - Ye ^ 3 - Yν ^ 3 = 0) ∧
    (Yν = t ∧ Qp + Qe = 0) ∧
    -- (2) Exact `B - L` shift on neutron, neutrino, and heavy-atom charges:
    (Qn = -t ∧ Qν = t ∧ Z * Qp + N * Qn + Z * Qe = -(N * t)) ∧
    -- (3) Majorana neutrality `Y_{ν_R} = 0` specifically enforces neutron, neutrino & heavy-atom neutrality:
    (Yν = 0 ↔ Qn = 0 ∧ Qν = 0) ∧
    (N ≠ 0 → (Yν = 0 ↔ Z * Qp + N * Qn + Z * Qe = 0)) ∧
    (Yν = 0 → Qu = 2 / 3 ∧ Qd = -(1 / 3 : ℝ) ∧ Qe = -1 ∧ Qp = 1) := by
  intro YQ YL Yu Yd Ye Yν Qu Qd Qν Qe Qp Qn
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ?_, ?_, ?_⟩
  · constructor
    · intro h0
      have ht : t = 0 := by dsimp only [Yν, YL] at h0; linarith
      constructor <;> dsimp only [Qn, Qν, Qu, Qd, YQ, YL] <;> linarith
    · rintro ⟨_, hν⟩
      dsimp only [Yν, Qν, YL] at *
      linarith
  · intro hN
    have hAtom : Z * Qp + N * Qn + Z * Qe = -(N * t) := by
      dsimp only [Qp, Qn, Qu, Qd, Qe, YQ, YL]; ring
    have hYν : Yν = t := by dsimp only [Yν, YL]; ring
    rw [hAtom, hYν]
    constructor
    · intro ht; rw [ht, mul_zero, neg_zero]
    · intro h0
      have hNt : N * t = 0 := by linarith
      exact (mul_eq_zero.mp hNt).resolve_left hN
  · intro h0
    have ht : t = 0 := by dsimp only [Yν, YL] at h0; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [Qu, Qd, Qe, Qp, YQ, YL] <;> linarith

/-! ### Part 6: Type-I Seesaw Mass Matrix (`prop:seesaw_neutrino`) -/

/-- **Type-I Neutrino Seesaw Matrix Identities & Strict Suppression Bound (`prop:seesaw_neutrino`)**:
For `ℳ_ν = [[0, m_D], [m_D, M_R]]` with eigenvalues `m_± = (M_R ± √(M_R² + 4 m_D²)) / 2`:
1. `det ℳ_ν = -m_D²` and `tr ℳ_ν = M_R`;
2. `m_+ + m_- = M_R`, `m_+ * m_- = -m_D²`, and both satisfy `λ² - M_R λ - m_D² = 0`;
3. For `M_R > 0` and `m_D ≠ 0`: `m_- < 0 < m_+`, `|m_-| = 2 m_D² / (M_R + √(M_R² + 4 m_D²))`,
   and the strict seesaw suppression bound `|m_-| < m_D² / M_R` holds identically! -/
theorem seesaw_det_trace_and_product {mD MR : ℝ} (hMR : 0 < MR) (hmD : mD ≠ 0) :
    let Mν : Matrix (Fin 2) (Fin 2) ℝ := !![0, mD; mD, MR]
    let D := Real.sqrt (MR ^ 2 + 4 * mD ^ 2)
    let mPlus := (MR + D) / 2
    let mMinus := (MR - D) / 2
    (Mν.det = -(mD ^ 2)) ∧
    (Mν.trace = MR) ∧
    (mPlus + mMinus = MR) ∧
    (mPlus * mMinus = -(mD ^ 2)) ∧
    (mPlus ^ 2 - MR * mPlus - mD ^ 2 = 0) ∧
    (mMinus ^ 2 - MR * mMinus - mD ^ 2 = 0) ∧
    (mMinus < 0 ∧ 0 < mPlus) ∧
    (|mMinus| = 2 * mD ^ 2 / (MR + D)) ∧
    (|mMinus| < mD ^ 2 / MR) := by
  intro Mν D mPlus mMinus
  have hmD2_pos : 0 < mD ^ 2 := sq_pos_of_ne_zero hmD
  have hD_sq : D ^ 2 = MR ^ 2 + 4 * mD ^ 2 := Real.sq_sqrt (by positivity)
  have hD_gt : MR < D := by
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    nlinarith [sq_nonneg (D - MR)]
  have hsum_pos : 0 < MR + D := by linarith
  have hsum0 : MR + D ≠ 0 := ne_of_gt hsum_pos
  have hMR0 : MR ≠ 0 := ne_of_gt hMR
  have hmMinus_neg : mMinus < 0 := by dsimp only [mMinus]; linarith
  have hmPlus_pos : 0 < mPlus := by dsimp only [mPlus]; linarith
  have habs : |mMinus| = 2 * mD ^ 2 / (MR + D) := by
    rw [abs_of_neg hmMinus_neg]
    dsimp only [mMinus]
    field_simp [hsum0]
    nlinarith [hD_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨hmMinus_neg, hmPlus_pos⟩, habs, ?_⟩
  · simp [Mν, Matrix.det_fin_two]; ring
  · simp [Mν, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · dsimp only [mPlus, mMinus]; ring
  · dsimp only [mPlus, mMinus]; linear_combination -(1 / 4 : ℝ) * hD_sq
  · dsimp only [mPlus]; linear_combination (1 / 4 : ℝ) * hD_sq
  · dsimp only [mMinus]; linear_combination (1 / 4 : ℝ) * hD_sq
  · rw [habs]
    rw [div_lt_div_iff₀ hsum_pos hMR]
    nlinarith

/-! ### Part 7: Exact `Cl(6)` Witt Ladder Algebra, Explicit `SU(3)_c` Generators & One-Generation Ideal on the Canonical Fano Triples (`thm:cho_one_gen`) -/

/-- Complexified octonions `ℂ ⊗_ℝ 𝕆` represented as pairs `(re, im) : Oct × Oct`,
acting strictly inside the associative internal factor `𝒱_int` (`thm:internal_tensor_boundary`). -/
abbrev OctC := Oct × Oct

/-- Explicit `ℂ`-module structure on `OctC = Oct × Oct` via `(a + b i) • (u, v) = (a u - b v, b u + a v)`. -/
noncomputable instance instModuleComplexOctC : Module ℂ OctC where
  smul z x := (z.re • x.1 - z.im • x.2, z.im • x.1 + z.re • x.2)
  one_smul x := by
    apply Prod.ext
    · change (1 : ℝ) • x.1 - (0 : ℝ) • x.2 = x.1; module
    · change (0 : ℝ) • x.1 + (1 : ℝ) • x.2 = x.2; module
  mul_smul z w x := by
    apply Prod.ext
    · change (z.re * w.re - z.im * w.im) • x.1 - (z.re * w.im + z.im * w.re) • x.2 =
        z.re • (w.re • x.1 - w.im • x.2) - z.im • (w.im • x.1 + w.re • x.2)
      module
    · change (z.re * w.im + z.im * w.re) • x.1 + (z.re * w.re - z.im * w.im) • x.2 =
        z.im • (w.re • x.1 - w.im • x.2) + z.re • (w.im • x.1 + w.re • x.2)
      module
  smul_zero z := by
    apply Prod.ext
    · change z.re • (0 : Oct) - z.im • (0 : Oct) = 0; module
    · change z.im • (0 : Oct) + z.re • (0 : Oct) = 0; module
  smul_add z x y := by
    apply Prod.ext
    · change z.re • (x.1 + y.1) - z.im • (x.2 + y.2) =
        (z.re • x.1 - z.im • x.2) + (z.re • y.1 - z.im • y.2)
      module
    · change z.im • (x.1 + y.1) + z.re • (x.2 + y.2) =
        (z.im • x.1 + z.re • x.2) + (z.im • y.1 + z.re • y.2)
      module
  add_smul z w x := by
    apply Prod.ext
    · change (z.re + w.re) • x.1 - (z.im + w.im) • x.2 =
        (z.re • x.1 - z.im • x.2) + (w.re • x.1 - w.im • x.2)
      module
    · change (z.im + w.im) • x.1 + (z.re + w.re) • x.2 =
        (z.im • x.1 + z.re • x.2) + (w.im • x.1 + w.re • x.2)
      module
  zero_smul x := by
    apply Prod.ext
    · change (0 : ℝ) • x.1 - (0 : ℝ) • x.2 = 0; module
    · change (0 : ℝ) • x.1 + (0 : ℝ) • x.2 = 0; module

/-- Explicit `ℂ`-linear isomorphism `OctC ≃ₗ[ℂ] (Fin 8 → ℂ)` establishing `dim_ℂ OctC = 8`. -/
noncomputable def octCEquivFin8 : OctC ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun x := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨x.1.c0, x.2.c0⟩
    | ⟨1, _⟩ => ⟨x.1.c1, x.2.c1⟩
    | ⟨2, _⟩ => ⟨x.1.c2, x.2.c2⟩
    | ⟨3, _⟩ => ⟨x.1.c3, x.2.c3⟩
    | ⟨4, _⟩ => ⟨x.1.c4, x.2.c4⟩
    | ⟨5, _⟩ => ⟨x.1.c5, x.2.c5⟩
    | ⟨6, _⟩ => ⟨x.1.c6, x.2.c6⟩
    | ⟨7, _⟩ => ⟨x.1.c7, x.2.c7⟩
  invFun f :=
    (⟨(f 0).re, (f 1).re, (f 2).re, (f 3).re, (f 4).re, (f 5).re, (f 6).re, (f 7).re⟩,
     ⟨(f 0).im, (f 1).im, (f 2).im, (f 3).im, (f 4).im, (f 5).im, (f 6).im, (f 7).im⟩)
  left_inv x := by apply Prod.ext <;> ext <;> rfl
  right_inv f := by funext k; fin_cases k <;> (apply Complex.ext <;> rfl)
  map_add' x y := by funext k; fin_cases k <;> (apply Complex.ext <;> simp)
  map_smul' z x := by
    funext k
    fin_cases k
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c0 = z.re * x.1.c0 - z.im * x.2.c0; simp
      · change (z.im • x.1 + z.re • x.2).c0 = z.re * x.2.c0 + z.im * x.1.c0; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c1 = z.re * x.1.c1 - z.im * x.2.c1; simp
      · change (z.im • x.1 + z.re • x.2).c1 = z.re * x.2.c1 + z.im * x.1.c1; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c2 = z.re * x.1.c2 - z.im * x.2.c2; simp
      · change (z.im • x.1 + z.re • x.2).c2 = z.re * x.2.c2 + z.im * x.1.c2; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c3 = z.re * x.1.c3 - z.im * x.2.c3; simp
      · change (z.im • x.1 + z.re • x.2).c3 = z.re * x.2.c3 + z.im * x.1.c3; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c4 = z.re * x.1.c4 - z.im * x.2.c4; simp
      · change (z.im • x.1 + z.re • x.2).c4 = z.re * x.2.c4 + z.im * x.1.c4; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c5 = z.re * x.1.c5 - z.im * x.2.c5; simp
      · change (z.im • x.1 + z.re • x.2).c5 = z.re * x.2.c5 + z.im * x.1.c5; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c6 = z.re * x.1.c6 - z.im * x.2.c6; simp
      · change (z.im • x.1 + z.re • x.2).c6 = z.re * x.2.c6 + z.im * x.1.c6; simp; ring
    · apply Complex.ext
      · change (z.re • x.1 - z.im • x.2).c7 = z.re * x.1.c7 - z.im * x.2.c7; simp
      · change (z.im • x.1 + z.re • x.2).c7 = z.re * x.2.c7 + z.im * x.1.c7; simp; ring

private def octCAdd (x y : OctC) : OctC := (x.1 + y.1, x.2 + y.2)
private def octCSub (x y : OctC) : OctC := (x.1 - y.1, x.2 - y.2)
private def octCNeg (x : OctC) : OctC := (-x.1, -x.2)
private def octCRSmul (r : ℝ) (x : OctC) : OctC := (r • x.1, r • x.2)
private def octCIMul (x : OctC) : OctC := (-x.2, x.1)

/-- Complex-linear lift of canonical octonion left multiplication `Oct.L u` to `ℂ ⊗_ℝ 𝕆`. -/
private def octCL (u : Oct) (x : OctC) : OctC := (Oct.L u x.1, Oct.L u x.2)

/-- The three oriented canonical Fano pairs multiplying to `+e₇`: `(6,1)`, `(2,5)`, `(3,4)`. -/
private def wittPair (j : Fin 3) : Oct × Oct :=
  match j with
  | 0 => (Oct.oe6, Oct.oe1)
  | 1 => (Oct.oe2, Oct.oe5)
  | 2 => (Oct.oe3, Oct.oe4)

/-- Witt annihilation operator `α_j = (1/2)(-L_{p₁} + i L_{p₂})` on `ℂ ⊗_ℝ 𝕆`. -/
private noncomputable def wittA (j : Fin 3) (x : OctC) : OctC :=
  let p := wittPair j
  octCRSmul (1 / 2) (octCAdd (octCNeg (octCL p.1 x)) (octCIMul (octCL p.2 x)))

/-- Witt creation operator `α_j† = (1/2)(L_{p₁} + i L_{p₂})` on `ℂ ⊗_ℝ 𝕆`. -/
private noncomputable def wittAdag (j : Fin 3) (x : OctC) : OctC :=
  let p := wittPair j
  octCRSmul (1 / 2) (octCAdd (octCL p.1 x) (octCIMul (octCL p.2 x)))

/-- Mode number operator `n_j = α_j† α_j` (`j ∈ Fin 3`). -/
private noncomputable def wittNum (j : Fin 3) (x : OctC) : OctC :=
  wittAdag j (wittA j x)

/-- Total Witt number operator `N = n₁ + n₂ + n₃`. -/
private noncomputable def wittN (x : OctC) : OctC :=
  octCAdd (octCAdd (wittNum 0 x) (wittNum 1 x)) (wittNum 2 x)

/-- Cartan `SU(3)_c` generator `T_3 = (1/2)(n₁ - n₂)`. -/
private noncomputable def wittT3 (x : OctC) : OctC :=
  octCRSmul (1 / 2) (octCSub (wittNum 0 x) (wittNum 1 x))

/-- Cartan `SU(3)_c` generator `T_8 = (1/(2√3))(n₁ + n₂ - 2 n₃)`. -/
private noncomputable def wittT8 (x : OctC) : OctC :=
  octCRSmul (1 / (2 * Real.sqrt 3))
    (octCSub (octCAdd (wittNum 0 x) (wittNum 1 x)) (octCRSmul 2 (wittNum 2 x)))

/-- Quadratic `SU(3)_c` Casimir formula `(2/3) N (3 - N)` on `OctC` (proved below to equal the
explicit sum of squares `su3Casimir = ∑ A : Fin 8, (su3Gen A)²`). -/
private noncomputable def wittC2 (x : OctC) : OctC :=
  octCRSmul (2 / 3) (octCSub (octCRSmul 3 (wittN x)) (wittN (wittN x)))

/-- Bilinear Witt matrix-unit operator `E_{jk} = α_j† α_k` on `OctC`. -/
private noncomputable def wittE (j k : Fin 3) (x : OctC) : OctC :=
  wittAdag j (wittA k x)

/-- Representation homomorphism `M ↦ ∑_{j,k} M_{jk} α_j† α_k` from `M₃(ℂ)` into `End_ℂ(OctC)`. -/
noncomputable def wittRep (M : Matrix (Fin 3) (Fin 3) ℂ) (x : OctC) : OctC :=
  ∑ j : Fin 3, ∑ k : Fin 3, M j k • wittE j k x

/-- All 8 explicit `SU(3)_c` Gell-Mann color generators `T^A = (1/2) ∑_{j,k} λ^A_{jk} α_j† α_k`
acting on `OctC = ℂ ⊗_ℝ 𝕆` (built directly from `gellMannT A` and the Witt ladder operators). -/
noncomputable def su3Gen (A : Fin 8) (x : OctC) : OctC :=
  wittRep (gellMannT A) x

/-- Explicit quadratic `SU(3)_c` Casimir operator `∑_{A=0}^7 (T^A)²` summed over all 8 generators. -/
noncomputable def su3Casimir (x : OctC) : OctC :=
  ∑ A : Fin 8, su3Gen A (su3Gen A x)

private lemma octL_oe1 (x : Oct) :
    Oct.oe1 * x = ⟨-x.c1, x.c0, -x.c3, x.c2, -x.c5, x.c4, x.c7, -x.c6⟩ := by
  ext <;> simp [Oct.oe1]

private lemma octL_oe2 (x : Oct) :
    Oct.oe2 * x = ⟨-x.c2, x.c3, x.c0, -x.c1, -x.c6, -x.c7, x.c4, x.c5⟩ := by
  ext <;> simp [Oct.oe2]

private lemma octL_oe3 (x : Oct) :
    Oct.oe3 * x = ⟨-x.c3, -x.c2, x.c1, x.c0, -x.c7, x.c6, -x.c5, x.c4⟩ := by
  ext <;> simp [Oct.oe3]

private lemma octL_oe4 (x : Oct) :
    Oct.oe4 * x = ⟨-x.c4, x.c5, x.c6, x.c7, x.c0, -x.c1, -x.c2, -x.c3⟩ := by
  ext <;> simp [Oct.oe4]

private lemma octL_oe5 (x : Oct) :
    Oct.oe5 * x = ⟨-x.c5, -x.c4, x.c7, -x.c6, x.c1, x.c0, x.c3, -x.c2⟩ := by
  ext <;> simp [Oct.oe5]

private lemma octL_oe6 (x : Oct) :
    Oct.oe6 * x = ⟨-x.c6, -x.c7, -x.c4, x.c5, x.c2, -x.c3, x.c0, x.c1⟩ := by
  ext <;> simp [Oct.oe6]

private lemma octL_oe7 (x : Oct) :
    Oct.oe7 * x = ⟨-x.c7, x.c6, -x.c5, -x.c4, x.c3, x.c2, -x.c1, x.c0⟩ := by
  ext <;> simp [Oct.oe7]

private lemma octL_sq_of_basis (a : Fin 7) (y : Oct) :
    Oct.L (Oct.oBasis a.succ) (Oct.L (Oct.oBasis a.succ) y) = -y := by
  have h := Oct.oct_clifford_anticomm a a y
  simp only [ite_true] at h
  have h2 : (2 : ℝ) • Oct.L (Oct.oBasis a.succ) (Oct.L (Oct.oBasis a.succ) y) = (2 : ℝ) • (-y) := by
    rw [two_smul, smul_neg, ← neg_smul]
    exact h
  exact smul_right_injective Oct (by norm_num : (2 : ℝ) ≠ 0) h2

private lemma octL_anticomm_of_basis {a b : Fin 7} (hab : a ≠ b) (y : Oct) :
    Oct.L (Oct.oBasis a.succ) (Oct.L (Oct.oBasis b.succ) y) +
      Oct.L (Oct.oBasis b.succ) (Oct.L (Oct.oBasis a.succ) y) = 0 := by
  have h := Oct.oct_clifford_anticomm a b y
  simp only [hab, ite_false] at h
  exact h

private lemma witt_car_same (a b : Fin 7) (hab : a ≠ b) (x : OctC) :
    let u := Oct.oBasis a.succ
    let v := Oct.oBasis b.succ
    let A := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCNeg (octCL u z)) (octCIMul (octCL v z)))
    let Ad := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCL u z) (octCIMul (octCL v z)))
    octCAdd (A (A x)) (A (A x)) = (0, 0) ∧
    octCAdd (Ad (Ad x)) (Ad (Ad x)) = (0, 0) ∧
    octCAdd (A (Ad x)) (Ad (A x)) = x := by
  intro u v A Ad
  have hu2 : ∀ y : Oct, Oct.L u (Oct.L u y) = -y := octL_sq_of_basis a
  have hv2 : ∀ y : Oct, Oct.L v (Oct.L v y) = -y := octL_sq_of_basis b
  have hvu : ∀ y : Oct, Oct.L v (Oct.L u y) = -Oct.L u (Oct.L v y) := fun y =>
    eq_neg_of_add_eq_zero_right (octL_anticomm_of_basis hab y)
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, hu2, hv2, hvu]
    apply Prod.ext <;> module
  · simp only [Ad, octCAdd, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, hu2, hv2, hvu]
    apply Prod.ext <;> module
  · simp only [A, Ad, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, hu2, hv2, hvu]
    apply Prod.ext <;> module

private lemma witt_car_disjoint {a1 b1 a2 b2 : Fin 7}
    (h1 : a1 ≠ a2) (h2 : a1 ≠ b2) (h3 : b1 ≠ a2) (h4 : b1 ≠ b2) (x : OctC) :
    let u1 := Oct.oBasis a1.succ; let v1 := Oct.oBasis b1.succ
    let u2 := Oct.oBasis a2.succ; let v2 := Oct.oBasis b2.succ
    let A1 := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCNeg (octCL u1 z)) (octCIMul (octCL v1 z)))
    let Ad1 := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCL u1 z) (octCIMul (octCL v1 z)))
    let A2 := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCNeg (octCL u2 z)) (octCIMul (octCL v2 z)))
    let Ad2 := fun z : OctC => octCRSmul (1 / 2) (octCAdd (octCL u2 z) (octCIMul (octCL v2 z)))
    octCAdd (A1 (A2 x)) (A2 (A1 x)) = (0, 0) ∧
    octCAdd (Ad1 (Ad2 x)) (Ad2 (Ad1 x)) = (0, 0) ∧
    octCAdd (A1 (Ad2 x)) (Ad2 (A1 x)) = (0, 0) := by
  intro u1 v1 u2 v2 A1 Ad1 A2 Ad2
  have ha12 : ∀ y : Oct, Oct.L u2 (Oct.L u1 y) = -Oct.L u1 (Oct.L u2 y) := fun y =>
    eq_neg_of_add_eq_zero_right (octL_anticomm_of_basis h1 y)
  have ha1b2 : ∀ y : Oct, Oct.L v2 (Oct.L u1 y) = -Oct.L u1 (Oct.L v2 y) := fun y =>
    eq_neg_of_add_eq_zero_right (octL_anticomm_of_basis h2 y)
  have hb1a2 : ∀ y : Oct, Oct.L u2 (Oct.L v1 y) = -Oct.L v1 (Oct.L u2 y) := fun y =>
    eq_neg_of_add_eq_zero_right (octL_anticomm_of_basis h3 y)
  have hb1b2 : ∀ y : Oct, Oct.L v2 (Oct.L v1 y) = -Oct.L v1 (Oct.L v2 y) := fun y =>
    eq_neg_of_add_eq_zero_right (octL_anticomm_of_basis h4 y)
  refine ⟨?_, ?_, ?_⟩
  · simp only [A1, A2, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, ha12, ha1b2, hb1a2, hb1b2]
    apply Prod.ext <;> module
  · simp only [Ad1, Ad2, octCAdd, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, ha12, ha1b2, hb1a2, hb1b2]
    apply Prod.ext <;> module
  · simp only [A1, Ad2, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul, ha12, ha1b2, hb1a2, hb1b2]
    apply Prod.ext <;> module

private lemma wittA_car_all (j k : Fin 3) (x : OctC) :
    octCAdd (wittA j (wittA k x)) (wittA k (wittA j x)) = (0, 0) ∧
    octCAdd (wittAdag j (wittAdag k x)) (wittAdag k (wittAdag j x)) = (0, 0) ∧
    octCAdd (wittA j (wittAdag k x)) (wittAdag k (wittA j x)) = if j = k then x else (0, 0) := by
  fin_cases j <;> fin_cases k
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using witt_car_same 5 0 (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 5) (b1 := 0) (a2 := 1) (b2 := 4)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 5) (b1 := 0) (a2 := 2) (b2 := 3)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 1) (b1 := 4) (a2 := 5) (b2 := 0)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using witt_car_same 1 4 (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 1) (b1 := 4) (a2 := 2) (b2 := 3)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 2) (b1 := 3) (a2 := 5) (b2 := 0)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using
      witt_car_disjoint (a1 := 2) (b1 := 3) (a2 := 1) (b2 := 4)
        (by decide) (by decide) (by decide) (by decide) x
  · simpa [wittA, wittAdag, wittPair, Oct.oBasis] using witt_car_same 2 3 (by decide) x

private lemma wittNum_eval_low :
    (∀ j : Fin 3, wittNum j (1, -Oct.oe7) = (0, 0)) ∧
    (wittNum 0 (Oct.oe6, Oct.oe1) = (Oct.oe6, Oct.oe1) ∧
     wittNum 1 (Oct.oe6, Oct.oe1) = (0, 0) ∧
     wittNum 2 (Oct.oe6, Oct.oe1) = (0, 0)) ∧
    (wittNum 0 (Oct.oe2, Oct.oe5) = (0, 0) ∧
     wittNum 1 (Oct.oe2, Oct.oe5) = (Oct.oe2, Oct.oe5) ∧
     wittNum 2 (Oct.oe2, Oct.oe5) = (0, 0)) ∧
    (wittNum 0 (Oct.oe3, Oct.oe4) = (0, 0) ∧
     wittNum 1 (Oct.oe3, Oct.oe4) = (0, 0) ∧
     wittNum 2 (Oct.oe3, Oct.oe4) = (Oct.oe3, Oct.oe4)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro j; fin_cases j <;>
      (simp only [wittNum, wittAdag, wittA, wittPair, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
         Oct.L_apply, octL_oe1, octL_oe2, octL_oe3, octL_oe4, octL_oe5, octL_oe6];
       apply Prod.ext <;> ext <;> simp [Oct.oe7])
  all_goals
    (simp only [wittNum, wittAdag, wittA, wittPair, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
       Oct.L_apply, octL_oe1, octL_oe2, octL_oe3, octL_oe4, octL_oe5, octL_oe6];
     apply Prod.ext <;> ext <;>
       simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6] <;> norm_num)

private lemma wittNum_eval_high :
    (wittNum 0 (Oct.oe1, Oct.oe6) = (0, 0) ∧
     wittNum 1 (Oct.oe1, Oct.oe6) = (Oct.oe1, Oct.oe6) ∧
     wittNum 2 (Oct.oe1, Oct.oe6) = (Oct.oe1, Oct.oe6)) ∧
    (wittNum 0 (Oct.oe5, Oct.oe2) = (Oct.oe5, Oct.oe2) ∧
     wittNum 1 (Oct.oe5, Oct.oe2) = (0, 0) ∧
     wittNum 2 (Oct.oe5, Oct.oe2) = (Oct.oe5, Oct.oe2)) ∧
    (wittNum 0 (Oct.oe4, Oct.oe3) = (Oct.oe4, Oct.oe3) ∧
     wittNum 1 (Oct.oe4, Oct.oe3) = (Oct.oe4, Oct.oe3) ∧
     wittNum 2 (Oct.oe4, Oct.oe3) = (0, 0)) ∧
    (wittNum 0 (Oct.oe7, -1) = (Oct.oe7, -1) ∧
     wittNum 1 (Oct.oe7, -1) = (Oct.oe7, -1) ∧
     wittNum 2 (Oct.oe7, -1) = (Oct.oe7, -1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    (simp only [wittNum, wittAdag, wittA, wittPair, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
       Oct.L_apply, octL_oe1, octL_oe2, octL_oe3, octL_oe4, octL_oe5, octL_oe6];
     apply Prod.ext <;> ext <;>
       simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7] <;> norm_num)

private lemma wittN_zero_and_smul :
    wittN (0, 0) = (0, 0) ∧ ∀ (r : ℝ) (x : OctC), wittN (octCRSmul r x) = octCRSmul r (wittN x) := by
  have hNum_zero : ∀ j : Fin 3, wittNum j (0, 0) = (0, 0) := by
    intro j
    simp only [wittNum, wittAdag, wittA, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_zero, neg_zero, add_zero, smul_zero]
  have hNum_smul : ∀ (j : Fin 3) (r : ℝ) (x : OctC),
      wittNum j (octCRSmul r x) = octCRSmul r (wittNum j x) := by
    intro j r x
    simp only [wittNum, wittAdag, wittA, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
      map_add, map_neg, map_smul]
    apply Prod.ext <;> module
  refine ⟨?_, ?_⟩
  · simp only [wittN, hNum_zero, octCAdd, add_zero]
  · intro r x
    simp only [wittN, hNum_smul]
    simp only [octCAdd, octCRSmul]
    apply Prod.ext <;> module

private lemma octCAdd_eq (x y : OctC) : octCAdd x y = x + y := rfl
private lemma octCSub_eq (x y : OctC) : octCSub x y = x - y := rfl
private lemma octCNeg_eq (x : OctC) : octCNeg x = -x := rfl
private lemma octCRSmul_eq (r : ℝ) (x : OctC) : octCRSmul r x = (r : ℂ) • x := by
  apply Prod.ext
  · change r • x.1 = r • x.1 - (0 : ℝ) • x.2; module
  · change r • x.2 = (0 : ℝ) • x.1 + r • x.2; module
private lemma octCIMul_eq (x : OctC) : octCIMul x = Complex.I • x := by
  apply Prod.ext
  · change -x.2 = (0 : ℝ) • x.1 - (1 : ℝ) • x.2; module
  · change x.1 = (1 : ℝ) • x.1 + (0 : ℝ) • x.2; module

private lemma octCL_add (u : Oct) (x y : OctC) : octCL u (x + y) = octCL u x + octCL u y := by
  apply Prod.ext <;> exact map_add (Oct.L u) _ _

private lemma octCL_smul (u : Oct) (z : ℂ) (x : OctC) : octCL u (z • x) = z • octCL u x := by
  apply Prod.ext
  · change Oct.L u (z.re • x.1 - z.im • x.2) = z.re • Oct.L u x.1 - z.im • Oct.L u x.2
    simp only [map_sub, map_smul]
  · change Oct.L u (z.im • x.1 + z.re • x.2) = z.im • Oct.L u x.1 + z.re • Oct.L u x.2
    simp only [map_add, map_smul]

private lemma wittA_add (j : Fin 3) (x y : OctC) : wittA j (x + y) = wittA j x + wittA j y := by
  simp only [wittA, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq, octCL_add]
  module

private lemma wittA_smul (j : Fin 3) (z : ℂ) (x : OctC) : wittA j (z • x) = z • wittA j x := by
  simp only [wittA, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq, octCL_smul]
  module

private lemma wittA_zero (j : Fin 3) : wittA j 0 = 0 := by
  simpa using wittA_smul j 0 0

private lemma wittAdag_add (j : Fin 3) (x y : OctC) : wittAdag j (x + y) = wittAdag j x + wittAdag j y := by
  simp only [wittAdag, octCRSmul_eq, octCAdd_eq, octCIMul_eq, octCL_add]
  module

private lemma wittAdag_smul (j : Fin 3) (z : ℂ) (x : OctC) : wittAdag j (z • x) = z • wittAdag j x := by
  simp only [wittAdag, octCRSmul_eq, octCAdd_eq, octCIMul_eq, octCL_smul]
  module

private lemma wittAdag_zero (j : Fin 3) : wittAdag j 0 = 0 := by
  simpa using wittAdag_smul j 0 0

private lemma wittE_add (j k : Fin 3) (x y : OctC) : wittE j k (x + y) = wittE j k x + wittE j k y := by
  simp only [wittE, wittA_add, wittAdag_add]

private lemma wittE_smul (j k : Fin 3) (z : ℂ) (x : OctC) : wittE j k (z • x) = z • wittE j k x := by
  simp only [wittE, wittA_smul, wittAdag_smul]

private lemma wittE_zero (j k : Fin 3) : wittE j k 0 = 0 := by
  simp only [wittE, wittA_zero, wittAdag_zero]

private lemma wittE_sum {ι : Type*} (s : Finset ι) (j k : Fin 3) (f : ι → OctC) :
    wittE j k (∑ i ∈ s, f i) = ∑ i ∈ s, wittE j k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wittE_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, wittE_add, ih, Finset.sum_insert ha]

private lemma wittRep_add (M : Matrix (Fin 3) (Fin 3) ℂ) (x y : OctC) :
    wittRep M (x + y) = wittRep M x + wittRep M y := by
  simp only [wittRep, wittE_add, smul_add, Finset.sum_add_distrib]

private lemma wittRep_smul (M : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) (x : OctC) :
    wittRep M (z • x) = z • wittRep M x := by
  simp only [wittRep, wittE_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _

private lemma wittRep_one (x : OctC) : wittRep 1 x = wittN x := by
  simp only [wittRep, wittN, wittNum, wittE, octCAdd_eq, Fin.sum_univ_three]
  simp

private lemma su3Gen_two_eq_wittT3 (x : OctC) : su3Gen 2 x = wittT3 x := by
  simp only [su3Gen, wittRep, gellMannT, wittT3, wittNum, wittE, octCRSmul_eq, octCSub_eq,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  module

private lemma su3Gen_seven_eq_wittT8 (x : OctC) : su3Gen 7 x = wittT8 x := by
  simp only [su3Gen, wittRep, gellMannT, wittT8, wittNum, wittE, octCRSmul_eq, octCAdd_eq,
    octCSub_eq, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  module

private lemma wittA_anticomm (j k : Fin 3) (x : OctC) :
    wittA j (wittA k x) = -wittA k (wittA j x) := by
  have h := (wittA_car_all j k x).1
  rw [octCAdd_eq] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma wittA_sq (j : Fin 3) (x : OctC) : wittA j (wittA j x) = 0 := by
  have h := (wittA_car_all j j x).1
  rw [octCAdd_eq] at h
  have h2 : (2 : ℂ) • wittA j (wittA j x) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma wittAdag_anticomm (j k : Fin 3) (x : OctC) :
    wittAdag j (wittAdag k x) = -wittAdag k (wittAdag j x) := by
  have h := (wittA_car_all j k x).2.1
  rw [octCAdd_eq] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma wittA_wittAdag (j k : Fin 3) (x : OctC) :
    wittA j (wittAdag k x) = (if j = k then x else 0) - wittAdag k (wittA j x) := by
  have h := (wittA_car_all j k x).2.2
  rw [octCAdd_eq] at h
  exact eq_sub_of_add_eq h

private lemma wittE_comm (j k l m : Fin 3) (x : OctC) :
    wittE j k (wittE l m x) - wittE l m (wittE j k x) =
      (if k = l then wittE j m x else 0) - (if m = j then wittE l k x else 0) := by
  have hsub1 : ∀ a b : OctC, wittAdag j (a - b) = wittAdag j a - wittAdag j b := by
    intro a b
    have hneg : wittAdag j (-b) = -wittAdag j b := by
      simpa using wittAdag_smul j (-1) b
    rw [sub_eq_add_neg, wittAdag_add, hneg, ← sub_eq_add_neg]
  have hsub2 : ∀ a b : OctC, wittAdag l (a - b) = wittAdag l a - wittAdag l b := by
    intro a b
    have hneg : wittAdag l (-b) = -wittAdag l b := by
      simpa using wittAdag_smul l (-1) b
    rw [sub_eq_add_neg, wittAdag_add, hneg, ← sub_eq_add_neg]
  have h1 : wittE j k (wittE l m x) =
      (if k = l then wittE j m x else 0) - wittAdag l (wittAdag j (wittA m (wittA k x))) := by
    change wittAdag j (wittA k (wittAdag l (wittA m x))) = _
    rw [wittA_wittAdag k l (wittA m x), hsub1]
    have hite : wittAdag j (if k = l then wittA m x else 0) = if k = l then wittE j m x else 0 := by
      split_ifs <;> simp [wittE, wittAdag_zero]
    rw [hite, wittAdag_anticomm j l, wittA_anticomm k m]
    have hneg1 : wittAdag j (-wittA m (wittA k x)) = -wittAdag j (wittA m (wittA k x)) := by
      simpa using wittAdag_smul j (-1) _
    have hneg2 : wittAdag l (-wittAdag j (wittA m (wittA k x))) =
        -wittAdag l (wittAdag j (wittA m (wittA k x))) := by
      simpa using wittAdag_smul l (-1) _
    rw [hneg1, hneg2, neg_neg]
  have h2 : wittE l m (wittE j k x) =
      (if m = j then wittE l k x else 0) - wittAdag l (wittAdag j (wittA m (wittA k x))) := by
    change wittAdag l (wittA m (wittAdag j (wittA k x))) = _
    rw [wittA_wittAdag m j (wittA k x), hsub2]
    have hite : wittAdag l (if m = j then wittA k x else 0) = if m = j then wittE l k x else 0 := by
      split_ifs <;> simp [wittE, wittAdag_zero]
    rw [hite]
  rw [h1, h2]
  abel

private lemma wittRep_comm (M N : Matrix (Fin 3) (Fin 3) ℂ) (x : OctC) :
    wittRep M (wittRep N x) - wittRep N (wittRep M x) = wittRep (M * N - N * M) x := by
  have hexp : ∀ P Q : Matrix (Fin 3) (Fin 3) ℂ,
      wittRep P (wittRep Q x) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          (P j k * Q l m) • wittE j k (wittE l m x) := by
    intro P Q
    dsimp only [wittRep]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [wittE_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wittE_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wittE_smul, smul_smul]
  rw [hexp M N, hexp N M]
  have hswap :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (N j k * M l m) • wittE j k (wittE l m x)) =
      ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • wittE l m (wittE j k x) := by
    let F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → OctC :=
      fun l m j k => (N l m * M j k) • wittE l m (wittE j k x)
    calc (∑ l : Fin 3, ∑ m : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F l m j k)
        = ∑ l : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, F l m j k :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, F l m j k := Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, F l m j k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, F l m j k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            (M j k * N l m) • wittE l m (wittE j k x) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            simp only [F, mul_comm]
  rw [hswap]
  have hsub :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • wittE j k (wittE l m x)) -
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • wittE l m (wittE j k x)) =
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • (if k = l then wittE j m x else 0)) -
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • (if m = j then wittE l k x else 0)) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_sub, wittE_comm, smul_sub]
  rw [hsub]
  have h1 :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • (if k = l then wittE j m x else 0)) =
      wittRep (M * N) x := by
    simp only [wittRep, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ k : Fin 3,
        (∑ l : Fin 3, ∑ m : Fin 3, (M j k * N l m) • (if k = l then wittE j m x else 0)) =
        ∑ m : Fin 3, (M j k * N k m) • wittE j m x := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp only [hinner]
    rw [Finset.sum_comm]
  have h2 :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (M j k * N l m) • (if m = j then wittE l k x else 0)) =
      wittRep (N * M) x := by
    simp only [wittRep, Matrix.mul_apply, Finset.sum_smul]
    have hinner : ∀ j k l : Fin 3,
        (∑ m : Fin 3, (M j k * N l m) • (if m = j then wittE l k x else 0)) =
        (N l j * M j k) • wittE l k x := by
      intro j k l
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro m _ hmj; simp [hmj]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [hinner]
    trans (∑ l : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (N l j * M j k) • wittE l k x)
    · rw [Finset.sum_comm]
      trans (∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, (N l j * M j k) • wittE l k x)
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [h1, h2]
  simp only [wittRep, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma wittE_mul_swap (j k : Fin 3) (x : OctC) :
    wittE j k (wittE k j x) =
      wittE j j x + (if j = k then wittE j j x else 0) - wittE j j (wittE k k x) := by
  have hsub : ∀ a b : OctC, wittAdag j (a - b) = wittAdag j a - wittAdag j b := by
    intro a b
    have hneg : wittAdag j (-b) = -wittAdag j b := by
      simpa using wittAdag_smul j (-1) b
    rw [sub_eq_add_neg, wittAdag_add, hneg, ← sub_eq_add_neg]
  have hbase : wittE j k (wittE k j x) =
      wittE j j x - wittAdag j (wittAdag k (wittA k (wittA j x))) := by
    change wittAdag j (wittA k (wittAdag k (wittA j x))) = _
    rw [wittA_wittAdag k k (wittA j x)]
    simp only [ite_true, hsub]
    rfl
  by_cases hjk : j = k
  · subst hjk
    have hsq : wittE j j (wittE j j x) = wittE j j x := by
      rw [hbase, wittA_sq, wittAdag_zero, wittAdag_zero, sub_zero]
    rw [hsq]
    simp only [ite_true]
    abel
  · simp only [hjk, ite_false, add_zero]
    rw [hbase, wittA_anticomm k j x]
    have hneg1 : wittAdag k (-wittA j (wittA k x)) = -wittAdag k (wittA j (wittA k x)) := by
      simpa using wittAdag_smul k (-1) _
    have hswap : wittAdag k (wittA j (wittA k x)) = -wittA j (wittAdag k (wittA k x)) := by
      have h := wittA_wittAdag j k (wittA k x)
      simp only [hjk, ite_false, zero_sub] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    have hneg2 : wittAdag j (- -wittA j (wittAdag k (wittA k x))) = wittE j j (wittE k k x) := by
      rw [neg_neg]; rfl
    rw [hneg1, hswap, hneg2]

private lemma su3Casimir_eq_wittC2 (x : OctC) : su3Casimir x = wittC2 x := by
  have hexp :
      su3Casimir x =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          (∑ A : Fin 8, gellMannT A j k * gellMannT A l m) • wittE j k (wittE l m x) := by
    dsimp only [su3Casimir, su3Gen]
    have hA : ∀ A : Fin 8,
        wittRep (gellMannT A) (wittRep (gellMannT A) x) =
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            (gellMannT A j k * gellMannT A l m) • wittE j k (wittE l m x) := by
      intro A
      dsimp only [wittRep]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [wittE_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [wittE_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [wittE_smul, smul_smul]
    simp only [hA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]
  have hsplit :
      su3Casimir x =
        (1 / 2 : ℂ) •
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            ((if j = m then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0)) • wittE j k (wittE l m x)) -
        (1 / 2 : ℂ) •
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            ((1 / 3 : ℂ) * (if j = k then (1 : ℂ) else 0) * (if l = m then (1 : ℂ) else 0)) •
              wittE j k (wittE l m x)) := by
    rw [hexp]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [gellMann_fierz_entry, mul_sub, sub_smul, mul_smul (1 / 2 : ℂ), mul_smul (1 / 2 : ℂ)]
  have hN_eq : ∀ y : OctC, wittN y = ∑ j : Fin 3, wittE j j y := by
    intro y; simp [wittN, wittNum, wittE, octCAdd_eq, Fin.sum_univ_three]
  have hN_sq : wittN (wittN x) = ∑ j : Fin 3, ∑ k : Fin 3, wittE j j (wittE k k x) := by
    rw [hN_eq (wittN x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN_eq x, wittE_sum]
  have hterm1 :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        ((if j = m then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0)) • wittE j k (wittE l m x)) =
      (4 : ℂ) • wittN x - wittN (wittN x) := by
    have hinner : ∀ j k : Fin 3,
        (∑ l : Fin 3, ∑ m : Fin 3,
          ((if j = m then (1 : ℂ) else 0) * (if k = l then (1 : ℂ) else 0)) • wittE j k (wittE l m x)) =
        wittE j k (wittE k j x) := by
      intro j k
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [Ne.symm hmj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp only [hinner, wittE_mul_swap]
    rw [hN_sq, hN_eq x]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag : ∀ j : Fin 3,
        (∑ _k : Fin 3, wittE j j x) + (∑ k : Fin 3, if j = k then wittE j j x else 0) =
        (4 : ℂ) • wittE j j x := by
      intro j
      have h1 : (∑ _k : Fin 3, wittE j j x) = (3 : ℂ) • wittE j j x := by
        simp; module
      have h2 : (∑ k : Fin 3, if j = k then wittE j j x else 0) = wittE j j x := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, h2]; module
    have hsum_diag :
        (∑ j : Fin 3, ∑ _k : Fin 3, wittE j j x) +
        (∑ j : Fin 3, ∑ k : Fin 3, if j = k then wittE j j x else 0) =
        (4 : ℂ) • ∑ j : Fin 3, wittE j j x := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => hdiag j
    rw [hsum_diag]
  have hterm2 :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        ((1 / 3 : ℂ) * (if j = k then (1 : ℂ) else 0) * (if l = m then (1 : ℂ) else 0)) •
          wittE j k (wittE l m x)) =
      (1 / 3 : ℂ) • wittN (wittN x) := by
    have hinner : ∀ j k : Fin 3,
        (∑ l : Fin 3, ∑ m : Fin 3,
          ((1 / 3 : ℂ) * (if j = k then (1 : ℂ) else 0) * (if l = m then (1 : ℂ) else 0)) •
            wittE j k (wittE l m x)) =
        if j = k then (1 / 3 : ℂ) • ∑ l : Fin 3, wittE j j (wittE l l x) else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        have hlm : ∀ l : Fin 3,
            (∑ m : Fin 3, ((1 / 3 : ℂ) * 1 * (if l = m then (1 : ℂ) else 0)) • wittE j j (wittE l m x)) =
            (1 / 3 : ℂ) • wittE j j (wittE l l x) := by
          intro l
          rw [Finset.sum_eq_single l]
          · simp
          · intro m _ hml; simp [Ne.symm hml]
          · intro h; exact absurd (Finset.mem_univ l) h
        simp only [ite_true, hlm, ← Finset.smul_sum]
      · simp [hjk]
    simp only [hinner]
    have hcollapse : ∀ j : Fin 3,
        (∑ k : Fin 3, if j = k then (1 / 3 : ℂ) • ∑ l : Fin 3, wittE j j (wittE l l x) else 0) =
        (1 / 3 : ℂ) • ∑ l : Fin 3, wittE j j (wittE l l x) := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [hcollapse, ← Finset.smul_sum, hN_sq]
  rw [hsplit, hterm1, hterm2]
  simp only [wittC2, octCRSmul_eq, octCSub_eq]
  push_cast
  module

/-- **Explicit 8-Generator `SU(3)_c` Witt Representation, Lie Homomorphism & Exact Quadratic
Casimir Theorem (`thm:cho_one_gen`)**:
Directly from the 8 explicit Gell-Mann color generators
`su3Gen A x = ∑_{j,k} (gellMannT A)_{jk} • α_j† (α_k x)` on `OctC = ℂ ⊗_ℝ 𝕆`:
1. Exact quadratic Casimir identity `∑_{A=0}^7 (su3Gen A)² x = (2/3) N (3 - N) x = wittC2 x`
   proved identically for EVERY `x : OctC` from the `SU(3)` Fierz identity and fermionic CAR;
2. The Cartan generators `su3Gen 2` and `su3Gen 7` coincide identically with `wittT3` and `wittT8`;
3. Exact `su(3)` Lie-algebra homomorphism `[su3Gen A, su3Gen B] = wittRep ([T^A, T^B])`;
4. Every color generator commutes identically with the Witt number operator `[su3Gen A, wittN] = 0`! -/
theorem su3_witt_generators_casimir_and_lie_algebra :
    (∀ x : OctC, su3Casimir x = wittC2 x) ∧
    (∀ x : OctC, su3Gen 2 x = wittT3 x ∧ su3Gen 7 x = wittT8 x) ∧
    (∀ A B : Fin 8, ∀ x : OctC,
      su3Gen A (su3Gen B x) - su3Gen B (su3Gen A x) =
        wittRep (gellMannT A * gellMannT B - gellMannT B * gellMannT A) x) ∧
    (∀ A : Fin 8, ∀ x : OctC, su3Gen A (wittN x) = wittN (su3Gen A x)) := by
  refine ⟨su3Casimir_eq_wittC2, fun x => ⟨su3Gen_two_eq_wittT3 x, su3Gen_seven_eq_wittT8 x⟩,
    fun A B x => wittRep_comm (gellMannT A) (gellMannT B) x, ?_⟩
  intro A x
  have h := wittRep_comm (gellMannT A) 1 x
  rw [Matrix.mul_one, Matrix.one_mul, sub_self] at h
  have h0 : wittRep (0 : Matrix (Fin 3) (Fin 3) ℂ) x = 0 := by simp [wittRep]
  rw [h0, wittRep_one, wittRep_one] at h
  exact sub_eq_zero.mp h

/-- **Exact `Cl(6)` Witt Ladder Algebra & 8-State Chiral Multiplet on the Canonical Fano Triples
(`thm:cho_one_gen`, `tab:cho_generation`)**:
Directly from the canonical octonion algebra `SGM.Algebra.Oct` (Fano triples
`(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)`):
1. The three Witt Fano pairs multiply to `+e₇`: `e₆ e₁ = e₂ e₅ = e₃ e₄ = +e₇`;
2. Exact 6-fold chirality product: `L_{e₁} L_{e₂} L_{e₃} L_{e₄} L_{e₅} L_{e₆} = +L_{e₇}` on all `x : Oct`;
3. Exact fermionic canonical anticommutation relations on `ℂ ⊗_ℝ 𝕆` for all `j, k ∈ Fin 3`:
   `{α_j, α_k} = 0`, `{α_j†, α_k†} = 0`, `{α_j, α_k†} = δ_{jk} Id`;
4. Starting from the exact Witt vacuum `v_ν = e₀ - i e₇` (`α_j v_ν = 0` for `j = 1,2,3`), the
   eight nonzero states `v_ν`, `d_j = α_j† v_ν`, `ū₁ = α₂† α₃† v_ν`, `ū₂ = α₃† α₁† v_ν`,
   `ū₃ = α₁† α₂† v_ν`, `e⁻ = α₁† α₂† α₃† v_ν` reproduce the exact Table `tab:cho_generation`
   spectrum `(N, Q = -N/3, T_3 = su3Gen 2, T_8 = su3Gen 7, C_2 = su3Casimir)`:
   - `ν` (`N=0, Q=0, T_3=0, T_8=0, C_2=0`),
   - `d₁, d₂, d₃` (`N=1, Q=-1/3, C_2=4/3, T_8 ∈ {+1/(2√3), +1/(2√3), -1/√3}`),
   - `ū₁, ū₂, ū₃` (`N=2, Q=-2/3, C_2=4/3, T_8 ∈ {-1/(2√3), -1/(2√3), +1/√3}`),
   - `e⁻` (`N=3, Q=-1, T_3=0, T_8=0, C_2=0`)! -/
theorem octonion_cl6_witt_car_canonical_fano :
    -- (1) Canonical Fano pairs multiplying to `+e₇`:
    (Oct.oe6 * Oct.oe1 = Oct.oe7 ∧ Oct.oe2 * Oct.oe5 = Oct.oe7 ∧ Oct.oe3 * Oct.oe4 = Oct.oe7) ∧
    -- (2) Exact chirality product `L₁ L₂ L₃ L₄ L₅ L₆ = +L₇`:
    (∀ x : Oct,
      Oct.L Oct.oe1 (Oct.L Oct.oe2 (Oct.L Oct.oe3 (Oct.L Oct.oe4 (Oct.L Oct.oe5 (Oct.L Oct.oe6 x))))) =
        Oct.L Oct.oe7 x) ∧
    -- (3) Exact fermionic CAR `{α_j, α_k} = 0`, `{α_j†, α_k†} = 0`, `{α_j, α_k†} = δ_{jk}`:
    (∀ j k : Fin 3, ∀ x : OctC,
      octCAdd (wittA j (wittA k x)) (wittA k (wittA j x)) = (0, 0) ∧
      octCAdd (wittAdag j (wittAdag k x)) (wittAdag k (wittAdag j x)) = (0, 0) ∧
      octCAdd (wittA j (wittAdag k x)) (wittAdag k (wittA j x)) = if j = k then x else (0, 0)) ∧
    -- (4) Exact 8-state chiral multiplet `(ν, d₁, d₂, d₃, ū₁, ū₂, ū₃, e⁻)` spectrum:
    (let vν : OctC := (1, -Oct.oe7)
     let d1 : OctC := wittAdag 0 vν
     let d2 : OctC := wittAdag 1 vν
     let d3 : OctC := wittAdag 2 vν
     let u1 : OctC := wittAdag 1 (wittAdag 2 vν)
     let u2 : OctC := wittAdag 2 (wittAdag 0 vν)
     let u3 : OctC := wittAdag 0 (wittAdag 1 vν)
     let el : OctC := wittAdag 0 (wittAdag 1 (wittAdag 2 vν))
     let s8 : ℝ := 1 / (2 * Real.sqrt 3)
     -- Vacuum annihilation:
     (∀ j : Fin 3, wittA j vν = (0, 0)) ∧
     -- All 8 states nonzero:
     (vν ≠ (0, 0) ∧ d1 ≠ (0, 0) ∧ d2 ≠ (0, 0) ∧ d3 ≠ (0, 0) ∧
      u1 ≠ (0, 0) ∧ u2 ≠ (0, 0) ∧ u3 ≠ (0, 0) ∧ el ≠ (0, 0)) ∧
     -- Exact number eigenvalues `{0, 1, 1, 1, 2, 2, 2, 3}` (giving `Q = -N/3 ∈ {0, -1/3, -2/3, -1}`):
     (wittN vν = (0, 0) ∧
      wittN d1 = d1 ∧ wittN d2 = d2 ∧ wittN d3 = d3 ∧
      wittN u1 = octCRSmul 2 u1 ∧ wittN u2 = octCRSmul 2 u2 ∧ wittN u3 = octCRSmul 2 u3 ∧
      wittN el = octCRSmul 3 el) ∧
     -- Exact 8-generator `SU(3)_c` Casimir `su3Casimir = {0, 4/3, 4/3, 4/3, 4/3, 4/3, 4/3, 0}`:
     (su3Casimir vν = (0, 0) ∧
      su3Casimir d1 = octCRSmul (4 / 3) d1 ∧ su3Casimir d2 = octCRSmul (4 / 3) d2 ∧ su3Casimir d3 = octCRSmul (4 / 3) d3 ∧
      su3Casimir u1 = octCRSmul (4 / 3) u1 ∧ su3Casimir u2 = octCRSmul (4 / 3) u2 ∧ su3Casimir u3 = octCRSmul (4 / 3) u3 ∧
      su3Casimir el = (0, 0)) ∧
     -- Exact `SU(3)_c` Cartan `T_3 = su3Gen 2` & `T_8 = su3Gen 7` weights distinguishing `3` (`d`) from `3̄` (`ū`):
     (su3Gen 2 vν = (0, 0) ∧ su3Gen 7 vν = (0, 0) ∧
      su3Gen 2 d1 = octCRSmul (1 / 2) d1 ∧ su3Gen 7 d1 = octCRSmul s8 d1 ∧
      su3Gen 2 d2 = octCRSmul (-(1 / 2)) d2 ∧ su3Gen 7 d2 = octCRSmul s8 d2 ∧
      su3Gen 2 d3 = (0, 0) ∧ su3Gen 7 d3 = octCRSmul (-2 * s8) d3 ∧
      su3Gen 2 u1 = octCRSmul (-(1 / 2)) u1 ∧ su3Gen 7 u1 = octCRSmul (-s8) u1 ∧
      su3Gen 2 u2 = octCRSmul (1 / 2) u2 ∧ su3Gen 7 u2 = octCRSmul (-s8) u2 ∧
      su3Gen 2 u3 = (0, 0) ∧ su3Gen 7 u3 = octCRSmul (2 * s8) u3 ∧
      su3Gen 2 el = (0, 0) ∧ su3Gen 7 el = (0, 0))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, wittA_car_all, ?_⟩
  · ext <;> simp [Oct.oe6, Oct.oe1, Oct.oe7]
  · ext <;> simp [Oct.oe2, Oct.oe5, Oct.oe7]
  · ext <;> simp [Oct.oe3, Oct.oe4, Oct.oe7]
  · intro x
    simp only [Oct.L_apply, octL_oe1, octL_oe2, octL_oe3, octL_oe4, octL_oe5, octL_oe6, octL_oe7]
    ext <;> simp
  · intro vν d1 d2 d3 u1 u2 u3 el s8
    -- Simplify explicit basis coordinates of all 8 states once:
    have hd1 : d1 = (Oct.oe6, Oct.oe1) := by
      simp only [d1, vν, wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe1, octL_oe6]
      apply Prod.ext <;> ext <;> simp [Oct.oe1, Oct.oe6, Oct.oe7] <;> norm_num
    have hd2 : d2 = (Oct.oe2, Oct.oe5) := by
      simp only [d2, vν, wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe2, octL_oe5]
      apply Prod.ext <;> ext <;> simp [Oct.oe2, Oct.oe5, Oct.oe7] <;> norm_num
    have hd3 : d3 = (Oct.oe3, Oct.oe4) := by
      simp only [d3, vν, wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe3, octL_oe4]
      apply Prod.ext <;> ext <;> simp [Oct.oe3, Oct.oe4, Oct.oe7] <;> norm_num
    have hu1 : u1 = (Oct.oe1, Oct.oe6) := by
      rw [show u1 = wittAdag 1 d3 from rfl, hd3]
      simp only [wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe2, octL_oe5]
      apply Prod.ext <;> ext <;> simp [Oct.oe1, Oct.oe3, Oct.oe4, Oct.oe6] <;> norm_num
    have hu2 : u2 = (Oct.oe5, Oct.oe2) := by
      rw [show u2 = wittAdag 2 d1 from rfl, hd1]
      simp only [wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe3, octL_oe4]
      apply Prod.ext <;> ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe5, Oct.oe6] <;> norm_num
    have hu3 : u3 = (Oct.oe4, Oct.oe3) := by
      rw [show u3 = wittAdag 0 d2 from rfl, hd2]
      simp only [wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe1, octL_oe6]
      apply Prod.ext <;> ext <;> simp [Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5] <;> norm_num
    have hel : el = (Oct.oe7, -1) := by
      rw [show el = wittAdag 0 u1 from rfl, hu1]
      simp only [wittAdag, wittPair, octCAdd, octCRSmul, octCIMul, octCL,
        Oct.L_apply, octL_oe1, octL_oe6]
      apply Prod.ext <;> ext <;> simp [Oct.oe1, Oct.oe6, Oct.oe7] <;> norm_num
    -- Mode-number eigenvalues `n_j` on all 8 explicit basis states:
    have hn_vν : ∀ j : Fin 3, wittNum j vν = (0, 0) := wittNum_eval_low.1
    have hn_d1 : wittNum 0 d1 = d1 ∧ wittNum 1 d1 = (0, 0) ∧ wittNum 2 d1 = (0, 0) := by
      rw [hd1]; exact wittNum_eval_low.2.1
    have hn_d2 : wittNum 0 d2 = (0, 0) ∧ wittNum 1 d2 = d2 ∧ wittNum 2 d2 = (0, 0) := by
      rw [hd2]; exact wittNum_eval_low.2.2.1
    have hn_d3 : wittNum 0 d3 = (0, 0) ∧ wittNum 1 d3 = (0, 0) ∧ wittNum 2 d3 = d3 := by
      rw [hd3]; exact wittNum_eval_low.2.2.2
    have hn_u1 : wittNum 0 u1 = (0, 0) ∧ wittNum 1 u1 = u1 ∧ wittNum 2 u1 = u1 := by
      rw [hu1]; exact wittNum_eval_high.1
    have hn_u2 : wittNum 0 u2 = u2 ∧ wittNum 1 u2 = (0, 0) ∧ wittNum 2 u2 = u2 := by
      rw [hu2]; exact wittNum_eval_high.2.1
    have hn_u3 : wittNum 0 u3 = u3 ∧ wittNum 1 u3 = u3 ∧ wittNum 2 u3 = (0, 0) := by
      rw [hu3]; exact wittNum_eval_high.2.2.1
    have hn_el : wittNum 0 el = el ∧ wittNum 1 el = el ∧ wittNum 2 el = el := by
      rw [hel]; exact wittNum_eval_high.2.2.2
    -- Linearity of `wittN` on real scalar multiples (for `wittC2`):
    have hN_zero : wittN (0, 0) = (0, 0) := wittN_zero_and_smul.1
    have hN_smul : ∀ (r : ℝ) (x : OctC), wittN (octCRSmul r x) = octCRSmul r (wittN x) :=
      wittN_zero_and_smul.2
    have hN_vν : wittN vν = (0, 0) := by
      simp [wittN, hn_vν, octCAdd]
    have hN_d1 : wittN d1 = d1 := by
      simp only [wittN, hn_d1.1, hn_d1.2.1, hn_d1.2.2, octCAdd, add_zero]
    have hN_d2 : wittN d2 = d2 := by
      simp only [wittN, hn_d2.1, hn_d2.2.1, hn_d2.2.2, octCAdd, zero_add, add_zero]
    have hN_d3 : wittN d3 = d3 := by
      simp only [wittN, hn_d3.1, hn_d3.2.1, hn_d3.2.2, octCAdd, zero_add]
    have hN_u1 : wittN u1 = octCRSmul 2 u1 := by
      simp only [wittN, hn_u1.1, hn_u1.2.1, hn_u1.2.2, octCAdd, octCRSmul, zero_add]
      apply Prod.ext <;> ext <;> simp <;> ring
    have hN_u2 : wittN u2 = octCRSmul 2 u2 := by
      simp only [wittN, hn_u2.1, hn_u2.2.1, hn_u2.2.2, octCAdd, octCRSmul, add_zero]
      apply Prod.ext <;> ext <;> simp <;> ring
    have hN_u3 : wittN u3 = octCRSmul 2 u3 := by
      simp only [wittN, hn_u3.1, hn_u3.2.1, hn_u3.2.2, octCAdd, octCRSmul, add_zero]
      apply Prod.ext <;> ext <;> simp <;> ring
    have hN_el : wittN el = octCRSmul 3 el := by
      simp only [wittN, hn_el.1, hn_el.2.1, hn_el.2.2, octCAdd, octCRSmul]
      apply Prod.ext <;> ext <;> simp <;> ring
    refine ⟨?_, ?_, ⟨hN_vν, hN_d1, hN_d2, hN_d3, hN_u1, hN_u2, hN_u3, hN_el⟩, ?_, ?_⟩
    · intro j; fin_cases j <;>
        (simp only [vν, wittA, wittPair, octCAdd, octCNeg, octCRSmul, octCIMul, octCL,
           Oct.L_apply, octL_oe1, octL_oe2, octL_oe3, octL_oe4, octL_oe5, octL_oe6];
         apply Prod.ext <;> ext <;> simp [Oct.oe7])
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congr_arg (fun p : OctC => p.1.c0) h; simp [vν] at this
      · rw [hd1]; intro h; have := congr_arg (fun p : OctC => p.1.c6) h; simp [Oct.oe6] at this
      · rw [hd2]; intro h; have := congr_arg (fun p : OctC => p.1.c2) h; simp [Oct.oe2] at this
      · rw [hd3]; intro h; have := congr_arg (fun p : OctC => p.1.c3) h; simp [Oct.oe3] at this
      · rw [hu1]; intro h; have := congr_arg (fun p : OctC => p.2.c6) h; simp [Oct.oe6] at this
      · rw [hu2]; intro h; have := congr_arg (fun p : OctC => p.1.c5) h; simp [Oct.oe5] at this
      · rw [hu3]; intro h; have := congr_arg (fun p : OctC => p.1.c4) h; simp [Oct.oe4] at this
      · rw [hel]; intro h; have := congr_arg (fun p : OctC => p.1.c7) h; simp [Oct.oe7] at this
    · simp only [su3Casimir_eq_wittC2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [wittC2, hN_vν, hN_zero, octCSub, octCRSmul]
      · rw [wittC2, hN_d1, hN_d1]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_d2, hN_d2]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_d3, hN_d3]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_u1, hN_smul, hN_u1]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_u2, hN_smul, hN_u2]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_u3, hN_smul, hN_u3]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp <;> ring
      · rw [wittC2, hN_el, hN_smul, hN_el]; simp only [octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
    · simp only [su3Gen_two_eq_wittT3, su3Gen_seven_eq_wittT8]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [wittT3, hn_vν, octCSub, octCRSmul]
      · simp [wittT8, hn_vν, octCAdd, octCSub, octCRSmul]
      · simp only [wittT3, hn_d1.1, hn_d1.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_d1.1, hn_d1.2.1, hn_d1.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp
      · simp only [wittT3, hn_d2.1, hn_d2.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_d2.1, hn_d2.2.1, hn_d2.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp
      · simp [wittT3, hn_d3.1, hn_d3.2.1, octCSub, octCRSmul]
      · simp only [wittT8, hn_d3.1, hn_d3.2.1, hn_d3.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp <;> ring
      · simp only [wittT3, hn_u1.1, hn_u1.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_u1.1, hn_u1.2.1, hn_u1.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp <;> ring
      · simp only [wittT3, hn_u2.1, hn_u2.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_u2.1, hn_u2.2.1, hn_u2.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp <;> ring
      · simp only [wittT3, hn_u3.1, hn_u3.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_u3.1, hn_u3.2.1, hn_u3.2.2, octCAdd, octCSub, octCRSmul, s8]
        apply Prod.ext <;> ext <;> simp <;> ring
      · simp only [wittT3, hn_el.1, hn_el.2.1, octCSub, octCRSmul]; apply Prod.ext <;> ext <;> simp
      · simp only [wittT8, hn_el.1, hn_el.2.1, hn_el.2.2, octCAdd, octCSub, octCRSmul]
        apply Prod.ext <;> ext <;> simp <;> ring

/-! ### Part 8: Chiral Bare-Mass Obstruction, Neutrino Oscillations, KM Generations & Strong-CP EDM (`prop:chiral_forces_higgs`,
`thm:neutrino_beats`, `thm:km_generations`, `prop:strong_cp_edm`) -/

/-- **Chiral `SU(2)_L` Bare-Mass Obstruction vs. Vector-Like Mass Locking (`prop:chiral_forces_higgs`)**:
1. Any vector-like unitary gauge symmetry (`Uᴴ U = I_n`) preserves scalar mass locking
   `Uᴴ (m • I_n) U = m • I_n` identically (permitting bare Dirac masses under `U(1)_em` and `SU(3)_c`);
2. By contrast, if `SU(2)_L` acts on the left-chiral doublet `φ_L` while leaving `φ_R` a singlet,
   gauge invariance `Uᴴ M = M` for all `U ∈ SU(2)` evaluated at the central element `-I_2 ∈ SU(2)`
   yields `-M = M`, algebraically forcing `M = 0`! -/
theorem chiral_su2_forbids_bare_mass :
    (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (m : ℂ),
      U.conjTranspose * U = 1 → U.conjTranspose * (m • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = m • 1) ∧
    (∀ M : Fin 2 → ℂ,
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ,
        U.conjTranspose * U = 1 → U.det = 1 → U.conjTranspose.mulVec M = M) →
      M = 0) := by
  refine ⟨?_, ?_⟩
  · intro n U m hU
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  · intro M hInv
    have hNegU : (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      simp
    have hNegDet : (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
      simp [Matrix.det_fin_two]
    have hNeg := hInv (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) hNegU hNegDet
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.neg_mulVec,
      Matrix.one_mulVec] at hNeg
    funext i
    have hi := congr_fun hNeg i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    have h2 : (2 : ℂ) * M i = 0 := by linear_combination -hi
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Exact `SU(2)_L` Conjugate Higgs Doublet Covariance & Yukawa Invariance (`prop:chiral_forces_higgs`)**:
With `i τ₂ = [[0, 1], [-1, 0]]`, for EVERY `U ∈ SU(2)` (`Uᴴ U = 1`, `det U = 1`):
1. Exact intertwining identity `i τ₂ * U* = U * i τ₂`;
2. The charge-conjugate Higgs doublet `Φ̃ = i τ₂ Φ*` transforms identically to `Φ` under `SU(2)_L`:
   `i τ₂ (U Φ)* = U (i τ₂ Φ*)`;
3. Both Yukawa bilinears `ψ_L† Φ` and `ψ_L† Φ̃` are strictly `SU(2)_L`-invariant;
4. At the Higgs vacuum expectation value `⟨Φ_H⟩ = (0, v / √2)ᵀ`, `⟨Φ̃_H⟩ = (v / √2, 0)ᵀ`! -/
theorem su2_conjugate_doublet_covariance
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) (hdet : U.det = 1)
    (ψL Φ : Fin 2 → ℂ) (v : ℝ) :
    let iTau2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let conjVec : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w i => star (w i)
    let Φtilde : Fin 2 → ℂ := iTau2.mulVec (conjVec Φ)
    let vev : Fin 2 → ℂ := ![0, ((v / Real.sqrt 2 : ℝ) : ℂ)]
    (iTau2 * U.map star = U * iTau2) ∧
    (iTau2.mulVec (conjVec (U.mulVec Φ)) = U.mulVec Φtilde) ∧
    (dotProduct (conjVec (U.mulVec ψL)) (U.mulVec Φ) = dotProduct (conjVec ψL) Φ) ∧
    (dotProduct (conjVec (U.mulVec ψL)) (iTau2.mulVec (conjVec (U.mulVec Φ))) =
      dotProduct (conjVec ψL) Φtilde) ∧
    (iTau2.mulVec (conjVec vev) = ![((v / Real.sqrt 2 : ℝ) : ℂ), 0]) := by
  intro iTau2 conjVec Φtilde vev
  have hAdj : U.conjTranspose = U.adjugate := by
    calc U.conjTranspose = U.conjTranspose * 1 := (Matrix.mul_one _).symm
      _ = U.conjTranspose * (U * U.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul]
      _ = (U.conjTranspose * U) * U.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = U.adjugate := by rw [hU, Matrix.one_mul]
  have h00 : starRingEnd ℂ (U 0 0) = U 1 1 := by
    have h := congr_fun (congr_fun hAdj 0) 0
    simpa [Matrix.adjugate_fin_two] using h
  have h10 : starRingEnd ℂ (U 1 0) = -U 0 1 := by
    have h := congr_fun (congr_fun hAdj 0) 1
    simpa [Matrix.adjugate_fin_two] using h
  have h01 : starRingEnd ℂ (U 0 1) = -U 1 0 := by
    have h := congr_fun (congr_fun hAdj 1) 0
    simpa [Matrix.adjugate_fin_two] using h
  have h11 : starRingEnd ℂ (U 1 1) = U 0 0 := by
    have h := congr_fun (congr_fun hAdj 1) 1
    simpa [Matrix.adjugate_fin_two] using h
  have hInter : iTau2 * U.map star = U * iTau2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [iTau2, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h01, h11]
  have hConjMul : conjVec (U.mulVec Φ) = (U.map star).mulVec (conjVec Φ) := by
    funext i
    simp [conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hTildeCov : iTau2.mulVec (conjVec (U.mulVec Φ)) = U.mulVec Φtilde := by
    rw [hConjMul, Matrix.mulVec_mulVec, hInter, ← Matrix.mulVec_mulVec]
  have hDotInv : ∀ w : Fin 2 → ℂ,
      dotProduct (conjVec (U.mulVec ψL)) (U.mulVec w) = dotProduct (conjVec ψL) w := by
    intro w
    have hstar : conjVec (U.mulVec ψL) = Matrix.vecMul (conjVec ψL) U.conjTranspose := by
      funext j
      simp [conjVec, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  refine ⟨hInter, hTildeCov, hDotInv Φ, ?_, ?_⟩
  · rw [hTildeCov]; exact hDotInv Φtilde
  · funext i
    fin_cases i <;> simp [iTau2, conjVec, vev, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Neutrino Oscillations as SGM Compton-Dispersion Frequency Beats (`thm:neutrino_beats`(1)–(2))**:
1. Exact relativistic dispersion beat identity (no small-mass approximation required):
   `ω₂(p) - ω₁(p) = (m₂² - m₁²) c⁴ / (ℏ (√(p² c² + m₂² c⁴) + √(p² c² + m₁² c⁴)))`;
2. Exact two-flavor transition probability from unitary frequency beats:
   `‖cosθ sinθ (-e^{-i ω₁ t} + e^{-i ω₂ t})‖² = sin²(2θ) sin²((ω₂ - ω₁) t / 2)`! -/
theorem neutrino_two_flavor_beat_probability
    {p c ℏ m₁ m₂ θ ω₁ ω₂ t : ℝ} (hp : 0 < p) (hc : 0 < c) (hℏ : 0 < ℏ) :
    let E₁ := Real.sqrt (p ^ 2 * c ^ 2 + m₁ ^ 2 * c ^ 4)
    let E₂ := Real.sqrt (p ^ 2 * c ^ 2 + m₂ ^ 2 * c ^ 4)
    let amp : ℂ := ((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
      (-Complex.exp (-(Complex.I * ((ω₁ * t : ℝ) : ℂ))) +
        Complex.exp (-(Complex.I * ((ω₂ * t : ℝ) : ℂ))))
    (E₂ / ℏ - E₁ / ℏ = (m₂ ^ 2 - m₁ ^ 2) * c ^ 4 / (ℏ * (E₂ + E₁))) ∧
    (Complex.normSq amp = (Real.sin (2 * θ)) ^ 2 * (Real.sin ((ω₂ - ω₁) * t / 2)) ^ 2) := by
  intro E₁ E₂ amp
  have hE₁_pos : 0 < E₁ := Real.sqrt_pos.mpr (by positivity)
  have hE₂_pos : 0 < E₂ := Real.sqrt_pos.mpr (by positivity)
  have hEsum_ne : E₂ + E₁ ≠ 0 := ne_of_gt (add_pos hE₂_pos hE₁_pos)
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hE₁_sq : E₁ ^ 2 = p ^ 2 * c ^ 2 + m₁ ^ 2 * c ^ 4 := Real.sq_sqrt (by positivity)
  have hE₂_sq : E₂ ^ 2 = p ^ 2 * c ^ 2 + m₂ ^ 2 * c ^ 4 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · field_simp [hℏ0, hEsum_ne]
    nlinarith [hE₁_sq, hE₂_sq]
  · have hphase : Complex.normSq
        (-Complex.exp (-(Complex.I * ((ω₁ * t : ℝ) : ℂ))) +
          Complex.exp (-(Complex.I * ((ω₂ * t : ℝ) : ℂ)))) =
        4 * (Real.sin ((ω₂ - ω₁) * t / 2)) ^ 2 := by
      have hexp : ∀ a : ℝ, Complex.exp (-(Complex.I * (a : ℂ))) =
          ⟨Real.cos a, -Real.sin a⟩ := by
        intro a
        rw [show -(Complex.I * (a : ℂ)) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        apply Complex.ext
        · simp [← Complex.ofReal_cos]
        · simp [← Complex.ofReal_sin]
      rw [hexp (ω₁ * t), hexp (ω₂ * t)]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.add_im,
        Complex.neg_im]
      have hsub : ω₂ * t - ω₁ * t = 2 * ((ω₂ - ω₁) * t / 2) := by ring
      have hcos_sub := Real.cos_sub (ω₂ * t) (ω₁ * t)
      have hcos_two : Real.cos (2 * ((ω₂ - ω₁) * t / 2)) =
          1 - 2 * Real.sin ((ω₂ - ω₁) * t / 2) ^ 2 := by
        linarith [Real.cos_two_mul' ((ω₂ - ω₁) * t / 2),
          Real.sin_sq_add_cos_sq ((ω₂ - ω₁) * t / 2)]
      have hs1 := Real.sin_sq_add_cos_sq (ω₁ * t)
      have hs2 := Real.sin_sq_add_cos_sq (ω₂ * t)
      rw [hsub, hcos_two] at hcos_sub
      nlinarith
    have hmul : Complex.normSq amp =
        (Real.cos θ * Real.sin θ) ^ 2 *
          Complex.normSq (-Complex.exp (-(Complex.I * ((ω₁ * t : ℝ) : ℂ))) +
            Complex.exp (-(Complex.I * ((ω₂ * t : ℝ) : ℂ)))) := by
      simp only [amp, map_mul, Complex.normSq_ofReal]
      ring
    rw [hmul, hphase, Real.sin_two_mul]
    ring

/-- **Unified `2×2` MSW Matter Frequency Operator & Exact Resonance Minimum (`thm:neutrino_beats`(3))**:
For the traceless two-flavor matter frequency matrix
`M_MSW = (1/2) [[-Δω cos(2θ) + ω_CC, Δω sin(2θ)], [Δω sin(2θ), +Δω cos(2θ) - ω_CC]]`:
1. `tr M_MSW = 0` and `det M_MSW = -(1/4) Δω_eff²` where
   `Δω_eff² = (Δω cos(2θ) - ω_CC)² + (Δω sin(2θ))²`;
2. Exact global minimum `(Δω sin(2θ))² ≤ Δω_eff²` for every `ω_CC : ℝ`, achieved if and only if
   `ω_CC = Δω cos(2θ)` (exact MSW resonance!);
3. At resonance (when `Δω sin(2θ) ≠ 0`), matter mixing is maximal: `sin²(2θ_m) = 1`! -/
theorem msw_resonance_minimal_gap (Δω θ ω_CC : ℝ) :
    let M_MSW : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • !![-(Δω * Real.cos (2 * θ)) + ω_CC, Δω * Real.sin (2 * θ);
                       Δω * Real.sin (2 * θ), Δω * Real.cos (2 * θ) - ω_CC]
    let Δω_eff_sq : ℝ := (Δω * Real.cos (2 * θ) - ω_CC) ^ 2 + (Δω * Real.sin (2 * θ)) ^ 2
    (M_MSW.trace = 0) ∧
    (M_MSW.det = -(1 / 4 : ℝ) * Δω_eff_sq) ∧
    ((Δω * Real.sin (2 * θ)) ^ 2 ≤ Δω_eff_sq) ∧
    (Δω_eff_sq = (Δω * Real.sin (2 * θ)) ^ 2 ↔ ω_CC = Δω * Real.cos (2 * θ)) ∧
    (ω_CC = Δω * Real.cos (2 * θ) → Δω * Real.sin (2 * θ) ≠ 0 →
      (Δω * Real.sin (2 * θ)) ^ 2 / Δω_eff_sq = 1) := by
  intro M_MSW Δω_eff_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [M_MSW, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  · simp [M_MSW, Matrix.det_fin_two, Δω_eff_sq]; ring
  · dsimp only [Δω_eff_sq]; linarith [sq_nonneg (Δω * Real.cos (2 * θ) - ω_CC)]
  · dsimp only [Δω_eff_sq]
    constructor
    · intro h
      have hsq : (Δω * Real.cos (2 * θ) - ω_CC) ^ 2 = 0 := by linarith
      have h0 : Δω * Real.cos (2 * θ) - ω_CC = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro h; rw [h]; ring
  · intro hres hne
    have heq : Δω_eff_sq = (Δω * Real.sin (2 * θ)) ^ 2 := by
      dsimp only [Δω_eff_sq]; rw [hres]; ring
    rw [heq, div_self (pow_ne_zero 2 hne)]

/-- **Kobayashi–Maskawa Minimum-Generation Theorem (`N_g ≥ 3` for CP Violation, `thm:km_generations`(1))**:
For an `N_g × N_g` unitary mixing matrix (`dim_ℝ U(N_g) = N_g²`):
1. Removing `2 N_g - 1` relative Dirac phases leaves `N_phys = (N_g - 1)²` physical parameters;
2. Subtracting `N_angles = N_g (N_g - 1) / 2` orthogonal angles leaves exact Dirac CP phases
   `N_CP = (N_g - 1)(N_g - 2) / 2` (and `N_Maj = N_g - 1` extra Majorana phases for generic mixing with nondegenerate charged leptons and nondegenerate nonzero neutrino masses);
3. Exact values: `N_CP(1) = 0`, `N_CP(2) = 0`, `N_CP(3) = 1`, `N_angles(3) = 3`, `N_Maj(3) = 2`;
4. For any integer `n ≥ 1`, `N_CP(n) > 0 ↔ 3 ≤ n` (proving `N_g ≥ 3` is strictly necessary for
   quark-sector CP violation!). -/
theorem km_cp_phase_count (Ng : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    let N_phys := fun x : ℚ => x ^ 2 - (2 * x - 1)
    let N_angles := fun x : ℚ => x * (x - 1) / 2
    let N_CP := fun x : ℚ => N_phys x - N_angles x
    let N_Maj := fun x : ℚ => (x ^ 2 - x) - N_angles x - N_CP x
    (N_phys Ng = (Ng - 1) ^ 2) ∧
    (N_CP Ng = (Ng - 1) * (Ng - 2) / 2) ∧
    (N_Maj Ng = Ng - 1) ∧
    (N_CP 1 = 0 ∧ N_CP 2 = 0 ∧ N_CP 3 = 1 ∧ N_angles 3 = 3 ∧ N_Maj 3 = 2) ∧
    (0 < N_CP (n : ℚ) ↔ 3 ≤ n) := by
  intro N_phys N_angles N_CP N_Maj
  refine ⟨by dsimp [N_phys]; ring, by dsimp [N_CP, N_phys, N_angles]; ring,
    by dsimp [N_Maj, N_CP, N_phys, N_angles]; ring, ?_, ?_⟩
  · dsimp [N_CP, N_phys, N_angles, N_Maj]; norm_num
  · have hform : N_CP (n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
      dsimp [N_CP, N_phys, N_angles]; ring
    rw [hform]
    constructor
    · intro hpos
      by_contra hlt
      have hle2 : n ≤ 2 := by omega
      interval_cases n <;> norm_num at hpos
    · intro hge3
      have h3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hge3
      have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
      have h2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
      positivity

/-- **Exact 6-Phase Jarlskog Rephasing Invariance (`thm:km_generations`(2))**:
For ANY `3×3` complex matrix `V` and arbitrary quark field rephasings
`V'_{ab} = e^{i(β_b - α_a)} V_{ab}` (`α, β : Fin 3 → ℝ`), the rephasing-invariant quartic
`V'_{us} V'_{cb} (V'_{ub})^* (V'_{cs})^*` equals `V_{us} V_{cb} V_{ub}^* V_{cs}^*` identically,
so `J_CKM = Im(V_{us} V_{cb} V_{ub}^* V_{cs}^*)` is strictly invariant under all 6 quark phases! -/
theorem jarlskog_rephasing_invariant
    (V : Matrix (Fin 3) (Fin 3) ℂ) (α β : Fin 3 → ℝ) :
    let V' : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun a b => Complex.exp (Complex.I * ((β b - α a : ℝ) : ℂ)) * V a b
    (V' 0 1 * V' 1 2 * star (V' 0 2) * star (V' 1 1) =
      V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)) ∧
    ((V' 0 1 * V' 1 2 * star (V' 0 2) * star (V' 1 1)).im =
      (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im) := by
  intro V'
  have hstar_exp : ∀ x : ℝ, star (Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (-(Complex.I * (x : ℂ))) := by
    intro x
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hprod : V' 0 1 * V' 1 2 * star (V' 0 2) * star (V' 1 1) =
      V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1) := by
    simp only [V', Matrix.of_apply, star_mul', hstar_exp]
    have hphase :
        Complex.exp (Complex.I * ((β 1 - α 0 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((β 2 - α 1 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((β 2 - α 0 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((β 1 - α 1 : ℝ) : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      have hzero : Complex.I * ((β 1 - α 0 : ℝ) : ℂ) + Complex.I * ((β 2 - α 1 : ℝ) : ℂ) +
          -(Complex.I * ((β 2 - α 0 : ℝ) : ℂ)) + -(Complex.I * ((β 1 - α 1 : ℝ) : ℂ)) = 0 := by
        push_cast; ring
      rw [hzero, Complex.exp_zero]
    calc Complex.exp (Complex.I * ((β 1 - α 0 : ℝ) : ℂ)) * V 0 1 *
            (Complex.exp (Complex.I * ((β 2 - α 1 : ℝ) : ℂ)) * V 1 2) *
            (Complex.exp (-(Complex.I * ((β 2 - α 0 : ℝ) : ℂ))) * star (V 0 2)) *
            (Complex.exp (-(Complex.I * ((β 1 - α 1 : ℝ) : ℂ))) * star (V 1 1))
        = (Complex.exp (Complex.I * ((β 1 - α 0 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((β 2 - α 1 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((β 2 - α 0 : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * ((β 1 - α 1 : ℝ) : ℂ)))) *
          (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)) := by ring
      _ = V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1) := by rw [hphase, one_mul]
  exact ⟨hprod, congr_arg Complex.im hprod⟩

/-- **Quaternionic Chiral Mass Phase Rest-Dipole Rotation (`prop:strong_cp_edm`)**:
On a rest state with chiral mass phase `m e^{-i θ_q γ⁵}` (`m > 0`, `c > 0`), where `φ_L = -φ_R exp(e₃ θ_q)`:
1. `φ_R star φ_L - φ_L star φ_R = (2 sin θ_q) • spinQuat φ_R`;
2. `-(φ_R e₃ star φ_L + φ_L e₃ star φ_R) = (2 cos θ_q) • spinQuat φ_R`;
3. `spinMagQuat q ℏ m φ_R φ_L = ((q ℏ / m) cos θ_q) • spinQuat φ_R`;
4. `spinPolQuat q ℏ m c φ_R φ_L = ((q ℏ / (m c)) sin θ_q) • spinQuat φ_R` (aligned with spin axis!);
5. At `θ_q = 0`, `spinPolQuat = 0` identically (recovering exact tree-level `d_e = 0`). -/
theorem chiral_mass_phase_rest_edm (q ℏ m c θq : ℝ) (hm : 0 < m) (hc : 0 < c) (φR : Quat) :
    let φL := -(φR * rightPhase θq)
    (φR * star φL - φL * star φR = (2 * Real.sin θq) • spinQuat φR) ∧
    (-(φR * e3 * star φL + φL * e3 * star φR) = (2 * Real.cos θq) • spinQuat φR) ∧
    (spinMagQuat q ℏ m φR φL = ((q * ℏ / m) * Real.cos θq) • spinQuat φR) ∧
    (spinPolQuat q ℏ m c φR φL = ((q * ℏ / (m * c)) * Real.sin θq) • spinQuat φR) ∧
    (spinPolQuat q ℏ m c φR (-(φR * rightPhase 0)) = 0) := by
  have _hm_ne : m ≠ 0 := ne_of_gt hm
  have _hc_ne : c ≠ 0 := ne_of_gt hc
  intro φL
  have hPolRaw : φR * star φL - φL * star φR = (2 * Real.sin θq) • spinQuat φR := by
    ext <;> simp [φL, rightPhase, spinQuat, e3] <;> ring
  have hMagRaw : -(φR * e3 * star φL + φL * e3 * star φR) = (2 * Real.cos θq) • spinQuat φR := by
    ext <;> simp [φL, rightPhase, spinQuat, e3] <;> ring
  refine ⟨hPolRaw, hMagRaw, ?_, ?_, ?_⟩
  · have hMagSum : φR * e3 * star φL + φL * e3 * star φR =
        (-(2 * Real.cos θq)) • spinQuat φR := by
      have := congr_arg Neg.neg hMagRaw
      simpa [neg_smul] using this
    simp only [spinMagQuat, hMagSum, smul_smul]
    congr 1; ring
  · simp only [spinPolQuat, hPolRaw, smul_smul]
    congr 1; ring
  · ext <;> simp [spinPolQuat, rightPhase]

/-! ### Part 9: Color-Singlet Meson Expectation, Wong Color-Norm Conservation, Cornell Force &
Explicit 16-Complex-Dimensional `Cl(6)` Module `OctC × OctC` (`[LEAN-GAP-5/6/7]`) -/

/-- Normalized color-singlet meson state `Ψ_singlet = (1/√3) ∑_{c=1}^3 |c c̄⟩` in `ℂ³ ⊗ ℂ³`. -/
noncomputable def psiMesonSinglet (i j : Fin 3) : ℂ :=
  if i = j then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0

private lemma gellMann_hermitian (A : Fin 8) (i j : Fin 3) :
    starRingEnd ℂ (gellMannT A i j) = gellMannT A j i := by
  fin_cases A <;> fin_cases i <;> fin_cases j <;> simp [gellMannT, map_ofNat]

private lemma sum_fin3_comm4 (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3, F i j i' j') =
    (∑ i : Fin 3, ∑ i' : Fin 3, ∑ j : Fin 3, ∑ j' : Fin 3, F i j i' j') := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

private lemma sum3_comm8 (G : Fin 3 → Fin 3 → Fin 8 → ℂ) :
    (∑ i : Fin 3, ∑ i' : Fin 3, ∑ A : Fin 8, G i i' A) =
    (∑ A : Fin 8, ∑ i : Fin 3, ∑ i' : Fin 3, G i i' A) := by
  calc (∑ i : Fin 3, ∑ i' : Fin 3, ∑ A : Fin 8, G i i' A)
      = ∑ i : Fin 3, ∑ A : Fin 8, ∑ i' : Fin 3, G i i' A := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ A : Fin 8, ∑ i : Fin 3, ∑ i' : Fin 3, G i i' A := Finset.sum_comm

private lemma sum8_swap_ac (G : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, G a b c) =
    (∑ c : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, G a b c) := by
  calc (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, G a b c)
      = ∑ b : Fin 8, ∑ a : Fin 8, ∑ c : Fin 8, G a b c := Finset.sum_comm
    _ = ∑ b : Fin 8, ∑ c : Fin 8, ∑ a : Fin 8, G a b c := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, G a b c := Finset.sum_comm

private lemma gellMann_meson_singlet_expectation :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
      starRingEnd ℂ (psiMesonSinglet i j) *
        (∑ A : Fin 8, gellMannT A i i' * (-(starRingEnd ℂ (gellMannT A j j')))) *
        psiMesonSinglet i' j') = -(4 / 3 : ℂ) := by
  have hs3sq : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hr3]; norm_num
  have hstep1 : ∀ i i' : Fin 3,
      (∑ j : Fin 3, ∑ j' : Fin 3,
        starRingEnd ℂ (psiMesonSinglet i j) *
          (∑ A : Fin 8, gellMannT A i i' * (-(starRingEnd ℂ (gellMannT A j j')))) *
          psiMesonSinglet i' j') =
      ((1 / 3 : ℂ) * ∑ A : Fin 8, gellMannT A i i' * (-(gellMannT A i' i))) := by
    intro i i'
    have hinner : ∀ j : Fin 3,
        (∑ j' : Fin 3,
          starRingEnd ℂ (psiMesonSinglet i j) *
            (∑ A : Fin 8, gellMannT A i i' * (-(starRingEnd ℂ (gellMannT A j j')))) *
            psiMesonSinglet i' j') =
        starRingEnd ℂ (psiMesonSinglet i j) *
          (∑ A : Fin 8, gellMannT A i i' * (-(starRingEnd ℂ (gellMannT A j i')))) *
          ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
      intro j
      rw [Finset.sum_eq_single i']
      · simp [psiMesonSinglet]
      · intro j' _ hne; simp [psiMesonSinglet, hne.symm]
      · intro h; exact absurd (Finset.mem_univ i') h
    simp only [hinner]
    rw [Finset.sum_eq_single i]
    · simp only [psiMesonSinglet, ite_true, Complex.conj_ofReal]
      have hh : ∀ A : Fin 8, starRingEnd ℂ (gellMannT A i i') = gellMannT A i' i :=
        fun A => gellMann_hermitian A i i'
      simp only [hh]
      calc ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            (∑ A : Fin 8, gellMannT A i i' * -gellMannT A i' i) *
            ((1 / Real.sqrt 3 : ℝ) : ℂ)
          = (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
            (∑ A : Fin 8, gellMannT A i i' * -gellMannT A i' i) := by ring
        _ = (1 / 3 : ℂ) * ∑ A : Fin 8, gellMannT A i i' * -gellMannT A i' i := by rw [hs3sq]
    · intro j _ hne; simp [psiMesonSinglet, hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [sum_fin3_comm4]
  simp only [hstep1, ← Finset.mul_sum]
  have hneg_in : ∀ i i' : Fin 3,
      (∑ A : Fin 8, gellMannT A i i' * -(gellMannT A i' i)) =
      -(∑ A : Fin 8, gellMannT A i i' * gellMannT A i' i) := by
    intro i i'; simp [mul_neg, Finset.sum_neg_distrib]
  simp only [hneg_in, Finset.sum_neg_distrib]
  rw [sum3_comm8 (fun i i' A => gellMannT A i i' * gellMannT A i' i)]
  have htr : ∀ A : Fin 8,
      (∑ i : Fin 3, ∑ i' : Fin 3, gellMannT A i i' * gellMannT A i' i) = (1 / 2 : ℂ) := by
    intro A
    have h1 : (∑ i : Fin 3, ∑ i' : Fin 3, gellMannT A i i' * gellMannT A i' i) =
        (gellMannT A * gellMannT A).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [h1]
    simpa using gellMann_trace_orth A A
  simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma wong_color_norm_zero
    (f : Fin 8 → Fin 8 → Fin 8 → ℝ) (hanti : ∀ a b c : Fin 8, f a b c = -f c b a)
    (A Q : Fin 8 → ℝ) :
    (∑ a : Fin 8, Q a * (∑ b : Fin 8, ∑ c : Fin 8, f a b c * A b * Q c)) = 0 := by
  let S := ∑ a : Fin 8, Q a * (∑ b : Fin 8, ∑ c : Fin 8, f a b c * A b * Q c)
  have hS_exp : S = ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, Q a * f a b c * A b * Q c := by
    dsimp only [S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hneg : S = -S := by
    calc S = ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, Q a * f a b c * A b * Q c := hS_exp
      _ = ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, -(Q c * f c b a * A b * Q a) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [hanti a b c]; ring
      _ = -(∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, Q c * f c b a * A b * Q a) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ c : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, Q c * f c b a * A b * Q a) := by
            congr 1; exact sum8_swap_ac (fun a b c => Q c * f c b a * A b * Q a)
      _ = -S := by rw [← hS_exp]
  linarith

/-- **Exact Color-Singlet Meson Casimir Expectation `⟨Ψ_singlet| ∑ T^A ⊗ (-T^{A*}) |Ψ_singlet⟩ = -4/3`,
Wong Color-Norm Conservation, and `HasDerivAt` Cornell Confinement Force (`thm:qcd_quaternionic`,
`thm:qcd_confinement_trace`, `[LEAN-GAP-5]`, `[LEAN-GAP-7]`)**:
1. Exact Hermiticity `(T^A)ᴴ = T^A` for all 8 explicit `3 × 3` Gell-Mann generators;
2. Normalized color-singlet meson state `Ψ_singlet = (1/√3) ∑_c |c c̄⟩` has unit norm `∑ |Ψ_{ij}|² = 1`
   and exact tensor-product color expectation
   `⟨Ψ_singlet| ∑_{A=1}^8 T^A ⊗ (-T^{A*}) |Ψ_singlet⟩ = -4/3` computed directly from `gellMannT`;
3. **Wong color-norm conservation**: for ANY antisymmetric `su(3)` structure constants
   `f^{ABC} = -f^{CBA}`, gauge potentials `A^B`, and color charges `Q^A`,
   `∑_A Q^A (∑_{B,C} f^{ABC} A^B Q^C) = 0` identically (`d/dt (∑_A (Q^A)²) = 0`);
4. **Exact `HasDerivAt` Cornell force**: differentiating `V_Cornell(r) = -(4/3)(α_s ℏ c)/r + σ r`
   at any `r ≠ 0` gives `V_Cornell'(r) = (4/3)(α_s ℏ c)/r² + σ`, so the radial force equals
   `-V_Cornell'(r) = -((4/3)(α_s ℏ c)/r² + σ)`! -/
theorem qcd_meson_singlet_wong_and_cornell_force
    {α_s ℏ c σ r : ℝ} (hr : r ≠ 0) :
    -- (1) Explicit Gell-Mann Hermiticity:
    (∀ A : Fin 8, (gellMannT A).conjTranspose = gellMannT A) ∧
    -- (2) Color-singlet meson state normalization and exact `-4/3` tensor expectation:
    ((∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (psiMesonSinglet i j)) = 1) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
        starRingEnd ℂ (psiMesonSinglet i j) *
          (∑ A : Fin 8, gellMannT A i i' * (-(starRingEnd ℂ (gellMannT A j j')))) *
          psiMesonSinglet i' j') = -(4 / 3 : ℂ)) ∧
    -- (3) Exact Wong color-norm conservation `∑_A Q^A (f^{ABC} A^B Q^C) = 0`:
    (∀ (f : Fin 8 → Fin 8 → Fin 8 → ℝ), (∀ a b c : Fin 8, f a b c = -f c b a) →
      ∀ (A Q : Fin 8 → ℝ),
        (∑ a : Fin 8, Q a * (∑ b : Fin 8, ∑ c : Fin 8, f a b c * A b * Q c)) = 0) ∧
    -- (4) Exact `HasDerivAt` Cornell potential derivative & radial force:
    (HasDerivAt (fun x : ℝ => -(4 / 3 : ℝ) * (α_s * ℏ * c) / x + σ * x)
      ((4 / 3 : ℝ) * (α_s * ℏ * c) / r ^ 2 + σ) r) := by
  have hherm : ∀ A : Fin 8, (gellMannT A).conjTranspose = gellMannT A := by
    intro A; ext i j; exact gellMann_hermitian A j i
  have hnorm : (∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (psiMesonSinglet i j)) = 1 := by
    have hsq3 : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [Fin.sum_univ_three, psiMesonSinglet, ite_true, ite_false,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      Complex.normSq_zero, Complex.normSq_ofReal, add_zero, zero_add]
    rw [show (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / Real.sqrt 3) ^ 2 by ring, hsq3]
    norm_num
  have hcornell :
      HasDerivAt (fun x : ℝ => -(4 / 3 : ℝ) * (α_s * ℏ * c) / x + σ * x)
        ((4 / 3 : ℝ) * (α_s * ℏ * c) / r ^ 2 + σ) r := by
    have h1 : HasDerivAt (fun x : ℝ => (-(4 / 3 : ℝ) * (α_s * ℏ * c)) * x⁻¹)
        ((-(4 / 3 : ℝ) * (α_s * ℏ * c)) * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_inv hr).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => σ * x) (σ * 1) r :=
      (hasDerivAt_id r).const_mul σ
    have hsum := h1.add h2
    convert hsum using 1
    · funext x; simp only [Pi.add_apply]; ring
    · field_simp [hr]
  exact ⟨hherm, hnorm, gellMann_meson_singlet_expectation, wong_color_norm_zero, hcornell⟩

/-- Complex conjugation on `OctC` defining the conjugate module `S̄`. -/
def octCConj (x : OctC) : OctC := (x.1, -x.2)

/-- Conjugate Witt number operator `N̄(y) = conj(N(conj y))` acting on `S̄`. -/
noncomputable def wittConjN (y : OctC) : OctC := octCConj (wittN (octCConj y))

/-- Full 16-state electric charge operator on `S ⊕ S̄ = OctC × OctC`:
`Q = -N/3` on the 8-dimensional minimal left ideal `S`, and `Q = +N/3` on the conjugate module `S̄`! -/
noncomputable def cl6Charge16 (xy : OctC × OctC) : OctC × OctC :=
  (octCRSmul (-(1 / 3)) (wittN xy.1), octCRSmul (1 / 3) (wittConjN xy.2))

/-- **Explicit 16-Complex-Dimensional One-Generation Module `S ⊕ S̄ = OctC × OctC` with Opposite
Electric Charges `Q = -N/3` on `S` and `Q = +N/3` on `S̄` (`thm:cho_one_gen`, `[LEAN-GAP-6]`,
`[CRITICAL-2]`)**:
1. Exact complex dimensions: `Module.finrank ℂ OctC = 8` (minimal left ideal `S`) and
   **`Module.finrank ℂ (OctC × OctC) = 16`** (`S ⊕ S̄`);
2. On the 8 basis states of `S × {0}`, `Q = -N/3` yields exact eigenvalues
   `{0, -1/3, -1/3, -1/3, -2/3, -2/3, -2/3, -1}`;
3. On the 8 conjugate basis states of `{0} × S̄`, `Q = +N/3` yields exact opposite eigenvalues
   `{0, +1/3, +1/3, +1/3, +2/3, +2/3, +2/3, +1}`! -/
theorem cl6_one_generation_16d_module :
    (Module.finrank ℂ OctC = 8) ∧
    (Module.finrank ℂ (OctC × OctC) = 16) ∧
    (∀ (x : OctC) (n : ℝ), wittN x = octCRSmul n x →
      cl6Charge16 (x, (0, 0)) = (octCRSmul (-n / 3) x, (0, 0)) ∧
      cl6Charge16 ((0, 0), octCConj x) = ((0, 0), octCRSmul (n / 3) (octCConj x))) ∧
    (let vν : OctC := (1, -Oct.oe7)
     let d1 : OctC := wittAdag 0 vν
     let d2 : OctC := wittAdag 1 vν
     let d3 : OctC := wittAdag 2 vν
     let u1 : OctC := wittAdag 1 (wittAdag 2 vν)
     let u2 : OctC := wittAdag 2 (wittAdag 0 vν)
     let u3 : OctC := wittAdag 0 (wittAdag 1 vν)
     let el : OctC := wittAdag 0 (wittAdag 1 (wittAdag 2 vν))
     -- Exact `Q = -N/3` on `S` and `Q = +N/3` on `S̄` across all 16 states:
     (cl6Charge16 (vν, (0, 0)) = ((0, 0), (0, 0)) ∧
      cl6Charge16 (d1, (0, 0)) = (octCRSmul (-(1 / 3)) d1, (0, 0)) ∧
      cl6Charge16 (d2, (0, 0)) = (octCRSmul (-(1 / 3)) d2, (0, 0)) ∧
      cl6Charge16 (d3, (0, 0)) = (octCRSmul (-(1 / 3)) d3, (0, 0)) ∧
      cl6Charge16 (u1, (0, 0)) = (octCRSmul (-(2 / 3)) u1, (0, 0)) ∧
      cl6Charge16 (u2, (0, 0)) = (octCRSmul (-(2 / 3)) u2, (0, 0)) ∧
      cl6Charge16 (u3, (0, 0)) = (octCRSmul (-(2 / 3)) u3, (0, 0)) ∧
      cl6Charge16 (el, (0, 0)) = (octCRSmul (-1) el, (0, 0))) ∧
     (cl6Charge16 ((0, 0), octCConj vν) = ((0, 0), (0, 0)) ∧
      cl6Charge16 ((0, 0), octCConj d1) = ((0, 0), octCRSmul (1 / 3) (octCConj d1)) ∧
      cl6Charge16 ((0, 0), octCConj d2) = ((0, 0), octCRSmul (1 / 3) (octCConj d2)) ∧
      cl6Charge16 ((0, 0), octCConj d3) = ((0, 0), octCRSmul (1 / 3) (octCConj d3)) ∧
      cl6Charge16 ((0, 0), octCConj u1) = ((0, 0), octCRSmul (2 / 3) (octCConj u1)) ∧
      cl6Charge16 ((0, 0), octCConj u2) = ((0, 0), octCRSmul (2 / 3) (octCConj u2)) ∧
      cl6Charge16 ((0, 0), octCConj u3) = ((0, 0), octCRSmul (2 / 3) (octCConj u3)) ∧
      cl6Charge16 ((0, 0), octCConj el) = ((0, 0), octCRSmul 1 (octCConj el)))) := by
  have hdim8 : Module.finrank ℂ OctC = 8 := by
    rw [LinearEquiv.finrank_eq octCEquivFin8, Module.finrank_pi]
    simp
  have hdim16 : Module.finrank ℂ (OctC × OctC) = 16 := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.prodCongr octCEquivFin8 octCEquivFin8),
      Module.finrank_prod, Module.finrank_pi]
    simp
  have hconj_inv : ∀ x : OctC, octCConj (octCConj x) = x := fun x => by
    apply Prod.ext <;> simp [octCConj]
  have hconj_zero : octCConj (0, 0) = (0, 0) := by apply Prod.ext <;> simp [octCConj]
  have hconj_smul : ∀ (r : ℝ) (x : OctC), octCConj (octCRSmul r x) = octCRSmul r (octCConj x) := by
    intro r x; apply Prod.ext <;> simp [octCConj, octCRSmul]
  have hN0 : wittN (0, 0) = (0, 0) := wittN_zero_and_smul.1
  have hcharge_eig : ∀ (x : OctC) (n : ℝ), wittN x = octCRSmul n x →
      cl6Charge16 (x, (0, 0)) = (octCRSmul (-n / 3) x, (0, 0)) ∧
      cl6Charge16 ((0, 0), octCConj x) = ((0, 0), octCRSmul (n / 3) (octCConj x)) := by
    intro x n hx
    constructor
    · apply Prod.ext
      · change octCRSmul (-(1 / 3)) (wittN x) = octCRSmul (-n / 3) x
        rw [hx]
        apply Prod.ext <;> simp only [octCRSmul, smul_smul] <;> congr 1 <;> ring
      · change octCRSmul (1 / 3) (octCConj (wittN (octCConj (0, 0)))) = (0, 0)
        rw [hconj_zero, hN0, hconj_zero]
        apply Prod.ext <;> simp [octCRSmul]
    · apply Prod.ext
      · change octCRSmul (-(1 / 3)) (wittN (0, 0)) = (0, 0)
        rw [hN0]; apply Prod.ext <;> simp [octCRSmul]
      · change octCRSmul (1 / 3) (octCConj (wittN (octCConj (octCConj x)))) =
          octCRSmul (n / 3) (octCConj x)
        rw [hconj_inv, hx, hconj_smul]
        apply Prod.ext <;> simp only [octCRSmul, smul_smul] <;> congr 1 <;> ring
  refine ⟨hdim8, hdim16, hcharge_eig, ?_⟩
  intro vν d1 d2 d3 u1 u2 u3 el
  have hspec := octonion_cl6_witt_car_canonical_fano.2.2.2.2.2.1
  have hvν : wittN vν = octCRSmul 0 vν := by
    rw [hspec.1]; apply Prod.ext <;> simp [octCRSmul]
  have hd1 : wittN d1 = octCRSmul 1 d1 := by
    rw [show wittN d1 = d1 from hspec.2.1]; apply Prod.ext <;> simp [octCRSmul]
  have hd2 : wittN d2 = octCRSmul 1 d2 := by
    rw [show wittN d2 = d2 from hspec.2.2.1]; apply Prod.ext <;> simp [octCRSmul]
  have hd3 : wittN d3 = octCRSmul 1 d3 := by
    rw [show wittN d3 = d3 from hspec.2.2.2.1]; apply Prod.ext <;> simp [octCRSmul]
  have hu1 : wittN u1 = octCRSmul 2 u1 := hspec.2.2.2.2.1
  have hu2 : wittN u2 = octCRSmul 2 u2 := hspec.2.2.2.2.2.1
  have hu3 : wittN u3 = octCRSmul 2 u3 := hspec.2.2.2.2.2.2.1
  have hel : wittN el = octCRSmul 3 el := hspec.2.2.2.2.2.2.2
  have hzero_smul : ∀ x : OctC, octCRSmul 0 x = (0, 0) := fun x => by
    apply Prod.ext <;> simp [octCRSmul]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [hzero_smul] using (hcharge_eig vν 0 hvν).1
  · have h := (hcharge_eig d1 1 hd1).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig d2 1 hd2).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig d3 1 hd3).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig u1 2 hu1).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig u2 2 hu2).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig u3 2 hu3).1; norm_num at h ⊢; exact h
  · have h := (hcharge_eig el 3 hel).1; norm_num at h ⊢; exact h
  · simpa [hzero_smul] using (hcharge_eig vν 0 hvν).2
  · exact (hcharge_eig d1 1 hd1).2
  · exact (hcharge_eig d2 1 hd2).2
  · exact (hcharge_eig d3 1 hd3).2
  · exact (hcharge_eig u1 2 hu1).2
  · exact (hcharge_eig u2 2 hu2).2
  · exact (hcharge_eig u3 2 hu3).2
  · have h := (hcharge_eig el 3 hel).2; norm_num at h ⊢; exact h

/-! ### Part 10: Explicit 16-State `S₁₆ = OctC × OctC` Chiral Electroweak Action,
`SU(3)_c × SU(2)_L × U(1)_Y` Commutators, Traces & Local Anomalies (`thm:cho_one_gen`, `thm:mirror_free_3gen_weinberg`) -/

/-- Conjugate `SU(3)_c` generator `-(T^A)^*` on `S̄`, defined via `octCConj`:
`T̄^A(y) = -conj(T^A(conj y))`. -/
noncomputable def su3GenBar (A : Fin 8) (y : OctC) : OctC :=
  -octCConj (su3Gen A (octCConj y))

/-- Full 16-state `SU(3)_c` color generator on `S₁₆ = S ⊕ S̄ = OctC × OctC`:
acts as `T^A` on `S` and `T̄^A = -(T^A)^*` on `S̄`. -/
noncomputable def su3Gen16 (A : Fin 8) (xy : OctC × OctC) : OctC × OctC :=
  (su3Gen A xy.1, su3GenBar A xy.2)

/-- `ℤ₂`-graded chiral `SU(2)_L` projector `P_L = (1/2)(1 + i L_{e₇})` on `OctC`:
projects identically onto `S_odd = span{d₁, d₂, d₃, e⁻}` in `S` and onto
`S̄_even = span{u₁, u₂, u₃, ν_L}` in `S̄`, while annihilating `S_even` and `S̄_odd`. -/
noncomputable def wittProjL (x : OctC) : OctC :=
  (1 / 2 : ℂ) • (x + Complex.I • octCL Oct.oe7 x)

/-- Chiral `SU(2)_L` generator `T_L^1` intertwining `S_odd` and `S̄_even` on `S₁₆ = OctC × OctC`. -/
noncomputable def su2L1 (xy : OctC × OctC) : OctC × OctC :=
  ((1 / 2 : ℂ) • wittProjL xy.2, (1 / 2 : ℂ) • wittProjL xy.1)

/-- Chiral `SU(2)_L` generator `T_L^2` intertwining `S_odd` and `S̄_even` on `S₁₆ = OctC × OctC`. -/
noncomputable def su2L2 (xy : OctC × OctC) : OctC × OctC :=
  ((Complex.I / 2 : ℂ) • wittProjL xy.2, (-(Complex.I / 2 : ℂ)) • wittProjL xy.1)

/-- Chiral `SU(2)_L` Cartan generator `T_L^3` (`-1/2` on `S_odd`, `+1/2` on `S̄_even`, `0` on `S_even ⊕ S̄_odd`). -/
noncomputable def su2L3 (xy : OctC × OctC) : OctC × OctC :=
  ((-(1 / 2 : ℂ)) • wittProjL xy.1, (1 / 2 : ℂ) • wittProjL xy.2)

/-- Indexed family of chiral `SU(2)_L` generators `(T_L^1, T_L^2, T_L^3)` on `S₁₆`. -/
noncomputable def su2Gen16 (a : Fin 3) (xy : OctC × OctC) : OctC × OctC :=
  match a with
  | 0 => su2L1 xy
  | 1 => su2L2 xy
  | 2 => su2L3 xy

/-- Electroweak weak hypercharge `Y = Q - T_L^3` on `S₁₆ = OctC × OctC` (at `Y_H = 1/2`). -/
noncomputable def cl6Hypercharge16 (xy : OctC × OctC) : OctC × OctC :=
  cl6Charge16 xy - su2L3 xy

/-- Standard Hermitian inner product `⟨x, y⟩` on `OctC ≃ ℂ⁸`. -/
noncomputable def octCInner (x y : OctC) : ℂ :=
  ∑ k : Fin 8, starRingEnd ℂ (octCEquivFin8 x k) * octCEquivFin8 y k

/-- Standard Hermitian inner product `⟨u, v⟩` on `S₁₆ = OctC × OctC ≃ ℂ¹⁶`. -/
noncomputable def s16Inner (u v : OctC × OctC) : ℂ :=
  octCInner u.1 v.1 + octCInner u.2 v.2

/-- Explicit 8-state Witt basis of the minimal left ideal `S`:
`(ν_R^c, d_L¹, d_L², d_L³, u_R^{c1}, u_R^{c2}, u_R^{c3}, e_L)`. -/
def s8Basis (r : Fin 8) : OctC :=
  match r with
  | ⟨0, _⟩ => (1, -Oct.oe7)
  | ⟨1, _⟩ => (Oct.oe6, Oct.oe1)
  | ⟨2, _⟩ => (Oct.oe2, Oct.oe5)
  | ⟨3, _⟩ => (Oct.oe3, Oct.oe4)
  | ⟨4, _⟩ => (Oct.oe1, Oct.oe6)
  | ⟨5, _⟩ => (Oct.oe5, Oct.oe2)
  | ⟨6, _⟩ => (Oct.oe4, Oct.oe3)
  | ⟨7, _⟩ => (Oct.oe7, -1)

/-- Explicit 16-state orthogonal basis of `S₁₆ = S ⊕ S̄` (`‖s16Basis k‖² = 2`):
indices `0..7` span `S × {0}` (`ν_R^c, d_L×3, u_R^c×3, e_L`);
indices `8..15` span `{0} × S̄` (`ν_L, d_R^c×3, u_L×3, e_R^c`). -/
def s16Basis (k : Fin 16) : OctC × OctC :=
  match k.val with
  | 0 => (s8Basis 0, 0)
  | 1 => (s8Basis 1, 0)
  | 2 => (s8Basis 2, 0)
  | 3 => (s8Basis 3, 0)
  | 4 => (s8Basis 4, 0)
  | 5 => (s8Basis 5, 0)
  | 6 => (s8Basis 6, 0)
  | 7 => (s8Basis 7, 0)
  | 8 => (0, octCConj (s8Basis 0))
  | 9 => (0, octCConj (s8Basis 1))
  | 10 => (0, octCConj (s8Basis 2))
  | 11 => (0, octCConj (s8Basis 3))
  | 12 => (0, octCConj (s8Basis 4))
  | 13 => (0, octCConj (s8Basis 5))
  | 14 => (0, octCConj (s8Basis 6))
  | _ => (0, octCConj (s8Basis 7))

/-- Basis-evaluated operator trace `Tr_{S₁₆}(Op) = (1/2) ∑_{k=0}^{15} ⟨b_k, Op(b_k)⟩` over
the 16 orthogonal basis states (`‖b_k‖² = 2`). -/
noncomputable def s16Trace (Op : (OctC × OctC) → (OctC × OctC)) : ℂ :=
  (1 / 2 : ℂ) * ∑ k : Fin 16, s16Inner (s16Basis k) (Op (s16Basis k))

private lemma octCConj_add (x y : OctC) : octCConj (x + y) = octCConj x + octCConj y := by
  apply Prod.ext
  · rfl
  · change -(x.2 + y.2) = -x.2 + -y.2; abel

private lemma octCConj_sub (x y : OctC) : octCConj (x - y) = octCConj x - octCConj y := by
  apply Prod.ext
  · rfl
  · change -(x.2 - y.2) = -x.2 - -y.2; abel

private lemma octCConj_neg (x : OctC) : octCConj (-x) = -octCConj x := by
  apply Prod.ext <;> simp [octCConj]

private lemma octCConj_inv (x : OctC) : octCConj (octCConj x) = x := by
  apply Prod.ext <;> simp [octCConj]

private lemma octCConj_smul (z : ℂ) (x : OctC) :
    octCConj (z • x) = starRingEnd ℂ z • octCConj x := by
  apply Prod.ext
  · change z.re • x.1 - z.im • x.2 = z.re • x.1 - (-z.im) • (-x.2); module
  · change -(z.im • x.1 + z.re • x.2) = (-z.im) • x.1 + z.re • (-x.2); module

private lemma octCConj_sum {ι : Type*} (s : Finset ι) (f : ι → OctC) :
    octCConj (∑ i ∈ s, f i) = ∑ i ∈ s, octCConj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Prod.ext <;> simp [octCConj]
  | @insert a s ha ih => rw [Finset.sum_insert ha, octCConj_add, ih, Finset.sum_insert ha]

private lemma octCConj_octCL (u : Oct) (x : OctC) :
    octCConj (octCL u x) = octCL u (octCConj x) := by
  apply Prod.ext
  · rfl
  · change -Oct.L u x.2 = Oct.L u (-x.2); exact (map_neg (Oct.L u) x.2).symm

private lemma octCConj_wittA (j : Fin 3) (x : OctC) :
    octCConj (wittA j (octCConj x)) = -wittAdag j x := by
  simp only [wittA, wittAdag, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq,
    octCConj_smul, octCConj_add, octCConj_neg, octCConj_octCL, octCConj_inv,
    Complex.conj_ofReal, Complex.conj_I]
  module

private lemma octCConj_wittAdag (j : Fin 3) (x : OctC) :
    octCConj (wittAdag j (octCConj x)) = -wittA j x := by
  simp only [wittA, wittAdag, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq,
    octCConj_smul, octCConj_add, octCConj_octCL, octCConj_inv,
    Complex.conj_ofReal, Complex.conj_I]
  module

private lemma octCConj_wittE (j k : Fin 3) (x : OctC) :
    octCConj (wittE j k (octCConj x)) = (if j = k then x else 0) - wittE k j x := by
  change octCConj (wittAdag j (wittA k (octCConj x))) = _
  rw [← octCConj_inv (wittA k (octCConj x)), octCConj_wittAdag, octCConj_wittA]
  have hneg : wittA j (-wittAdag k x) = -wittA j (wittAdag k x) := by
    simpa using wittA_smul j (-1) (wittAdag k x)
  rw [hneg, neg_neg, wittA_wittAdag]
  rfl

private lemma wittConjN_eq (y : OctC) : wittConjN y = (3 : ℂ) • y - wittN y := by
  have hN : ∀ z : OctC, wittN z = ∑ j : Fin 3, wittE j j z := fun z => by
    simp [wittN, wittNum, wittE, octCAdd_eq, Fin.sum_univ_three]
  dsimp only [wittConjN]
  rw [hN, octCConj_sum]
  simp only [octCConj_wittE, ite_true, Finset.sum_sub_distrib, ← hN]
  have h3 : (∑ _j : Fin 3, y) = (3 : ℂ) • y := by simp; module
  rw [h3]

private lemma gellMann_trace_zero (A : Fin 8) : (∑ j : Fin 3, gellMannT A j j) = 0 := by
  fin_cases A <;> simp [Fin.sum_univ_three, gellMannT]
  ring

private lemma su3GenBar_eq_su3Gen (A : Fin 8) (y : OctC) : su3GenBar A y = su3Gen A y := by
  dsimp only [su3GenBar, su3Gen, wittRep]
  rw [octCConj_sum]
  have hrow : ∀ j : Fin 3,
      octCConj (∑ k : Fin 3, gellMannT A j k • wittE j k (octCConj y)) =
        gellMannT A j j • y - ∑ k : Fin 3, gellMannT A k j • wittE k j y := by
    intro j
    rw [octCConj_sum]
    simp only [octCConj_smul, octCConj_wittE, gellMann_hermitian, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.sum_smul, gellMann_trace_zero, zero_smul,
    zero_sub, neg_neg]
  rw [Finset.sum_comm]

private lemma octCL_oe7_sq (x : OctC) : octCL Oct.oe7 (octCL Oct.oe7 x) = -x := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7]; ext <;> simp)

private lemma octCL_oe7_anticomm_1 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe1 x) = -octCL Oct.oe1 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe1]; ext <;> simp)

private lemma octCL_oe7_anticomm_2 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe2 x) = -octCL Oct.oe2 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe2]; ext <;> simp)

private lemma octCL_oe7_anticomm_3 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe3 x) = -octCL Oct.oe3 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe3]; ext <;> simp)

private lemma octCL_oe7_anticomm_4 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe4 x) = -octCL Oct.oe4 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe4]; ext <;> simp)

private lemma octCL_oe7_anticomm_5 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe5 x) = -octCL Oct.oe5 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe5]; ext <;> simp)

private lemma octCL_oe7_anticomm_6 (x : OctC) :
    octCL Oct.oe7 (octCL Oct.oe6 x) = -octCL Oct.oe6 (octCL Oct.oe7 x) := by
  apply Prod.ext <;> (simp only [octCL, Oct.L_apply, octL_oe7, octL_oe6]; ext <;> simp)

private lemma octCL_oe7_anticomm_wittA (j : Fin 3) (x : OctC) :
    octCL Oct.oe7 (wittA j x) = -wittA j (octCL Oct.oe7 x) := by
  fin_cases j
  · simp only [wittA, wittPair, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq,
      octCL_smul, octCL_add]
    have hneg : octCL Oct.oe7 (-octCL Oct.oe6 x) = -octCL Oct.oe7 (octCL Oct.oe6 x) := by
      simpa using octCL_smul Oct.oe7 (-1) (octCL Oct.oe6 x)
    rw [hneg, octCL_oe7_anticomm_6, octCL_oe7_anticomm_1]; module
  · simp only [wittA, wittPair, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq,
      octCL_smul, octCL_add]
    have hneg : octCL Oct.oe7 (-octCL Oct.oe2 x) = -octCL Oct.oe7 (octCL Oct.oe2 x) := by
      simpa using octCL_smul Oct.oe7 (-1) (octCL Oct.oe2 x)
    rw [hneg, octCL_oe7_anticomm_2, octCL_oe7_anticomm_5]; module
  · simp only [wittA, wittPair, octCRSmul_eq, octCAdd_eq, octCNeg_eq, octCIMul_eq,
      octCL_smul, octCL_add]
    have hneg : octCL Oct.oe7 (-octCL Oct.oe3 x) = -octCL Oct.oe7 (octCL Oct.oe3 x) := by
      simpa using octCL_smul Oct.oe7 (-1) (octCL Oct.oe3 x)
    rw [hneg, octCL_oe7_anticomm_3, octCL_oe7_anticomm_4]; module

private lemma octCL_oe7_anticomm_wittAdag (j : Fin 3) (x : OctC) :
    octCL Oct.oe7 (wittAdag j x) = -wittAdag j (octCL Oct.oe7 x) := by
  fin_cases j
  · simp only [wittAdag, wittPair, octCRSmul_eq, octCAdd_eq, octCIMul_eq, octCL_smul, octCL_add]
    rw [octCL_oe7_anticomm_6, octCL_oe7_anticomm_1]; module
  · simp only [wittAdag, wittPair, octCRSmul_eq, octCAdd_eq, octCIMul_eq, octCL_smul, octCL_add]
    rw [octCL_oe7_anticomm_2, octCL_oe7_anticomm_5]; module
  · simp only [wittAdag, wittPair, octCRSmul_eq, octCAdd_eq, octCIMul_eq, octCL_smul, octCL_add]
    rw [octCL_oe7_anticomm_3, octCL_oe7_anticomm_4]; module

private lemma octCL_oe7_comm_wittE (j k : Fin 3) (x : OctC) :
    octCL Oct.oe7 (wittE j k x) = wittE j k (octCL Oct.oe7 x) := by
  change octCL Oct.oe7 (wittAdag j (wittA k x)) = wittAdag j (wittA k (octCL Oct.oe7 x))
  rw [octCL_oe7_anticomm_wittAdag, octCL_oe7_anticomm_wittA]
  have hneg : wittAdag j (-wittA k (octCL Oct.oe7 x)) = -wittAdag j (wittA k (octCL Oct.oe7 x)) := by
    simpa using wittAdag_smul j (-1) _
  rw [hneg, neg_neg]

private lemma wittProjL_add (x y : OctC) : wittProjL (x + y) = wittProjL x + wittProjL y := by
  simp only [wittProjL, octCL_add]; module

private lemma wittProjL_smul (z : ℂ) (x : OctC) : wittProjL (z • x) = z • wittProjL x := by
  simp only [wittProjL, octCL_smul]; module

private lemma wittProjL_zero : wittProjL 0 = 0 := by
  simpa using wittProjL_smul 0 0

private lemma wittProjL_idem (x : OctC) : wittProjL (wittProjL x) = wittProjL x := by
  simp only [wittProjL, octCL_add, octCL_smul, octCL_oe7_sq, smul_add, smul_smul, smul_neg]
  have h1 : (1 / 2 : ℂ) * (Complex.I * ((1 / 2 : ℂ) * Complex.I)) = -(1 / 4 : ℂ) := by
    calc (1 / 2 : ℂ) * (Complex.I * ((1 / 2 : ℂ) * Complex.I))
        = (1 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [h1]; module

private lemma wittProjL_comm_wittRep (M : Matrix (Fin 3) (Fin 3) ℂ) (x : OctC) :
    wittRep M (wittProjL x) = wittProjL (wittRep M x) := by
  have hE : ∀ j k : Fin 3, wittE j k (wittProjL x) = wittProjL (wittE j k x) := by
    intro j k
    simp only [wittProjL, wittE_smul, wittE_add, octCL_oe7_comm_wittE]
  simp only [wittRep, Fin.sum_univ_three, wittProjL_add, wittProjL_smul, hE]

private lemma wittProjL_comm_wittN (x : OctC) : wittN (wittProjL x) = wittProjL (wittN x) := by
  simpa [wittRep_one] using wittProjL_comm_wittRep 1 x

private lemma octCInner_smul_right (z : ℂ) (x y : OctC) :
    octCInner x (z • y) = z * octCInner x y := by
  simp only [octCInner, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma octCInner_zero_left (y : OctC) : octCInner (0, 0) y = 0 := by
  apply Complex.ext <;> simp [octCInner, Fin.sum_univ_eight, octCEquivFin8]

private lemma octCInner_zero_right (x : OctC) : octCInner x (0, 0) = 0 := by
  apply Complex.ext <;> simp [octCInner, Fin.sum_univ_eight, octCEquivFin8]

private lemma octCInner_conj_conj (x y : OctC) :
    octCInner (octCConj x) (octCConj y) = starRingEnd ℂ (octCInner x y) := by
  simp only [octCInner, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hconj : ∀ (u : OctC) (k : Fin 8),
      octCEquivFin8 (octCConj u) k = starRingEnd ℂ (octCEquivFin8 u k) := by
    intro u k
    fin_cases k <;> (apply Complex.ext <;> simp [octCEquivFin8, octCConj])
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hconj x k, hconj y k]
  simp

private lemma s16Inner_smul_right (z : ℂ) (u v : OctC × OctC) :
    s16Inner u (z • v) = z * s16Inner u v := by
  simp only [s16Inner, Prod.smul_fst, Prod.smul_snd, octCInner_smul_right]
  ring

private lemma s8Basis_orth (j k : Fin 8) :
    octCInner (s8Basis j) (s8Basis k) = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    (apply Complex.ext <;>
      simp [octCInner, Fin.sum_univ_eight, octCEquivFin8, s8Basis,
        Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7])
  all_goals norm_num

private lemma s16Basis_eq_if (k : Fin 16) :
    s16Basis k = if h : k.val < 8 then (s8Basis ⟨k.val, h⟩, 0)
      else (0, octCConj (s8Basis ⟨k.val - 8, by omega⟩)) := by
  fin_cases k <;> rfl

private lemma s16Basis_orth (j k : Fin 16) :
    s16Inner (s16Basis j) (s16Basis k) = if j = k then 2 else 0 := by
  have h0l : ∀ y : OctC, octCInner 0 y = 0 := octCInner_zero_left
  have h0r : ∀ x : OctC, octCInner x 0 = 0 := octCInner_zero_right
  rw [s16Basis_eq_if j, s16Basis_eq_if k]
  by_cases hj : j.val < 8 <;> by_cases hk : k.val < 8
  · simp only [hj, hk, ↓reduceDIte, s16Inner, h0l, add_zero, s8Basis_orth]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (⟨j.val, hj⟩ : Fin 8) ≠ ⟨k.val, hk⟩ := by
        intro h
        have hv : j.val = k.val := congr_arg (Fin.val : Fin 8 → ℕ) h
        exact hjk (Fin.ext hv)
      simp [hjk, hne]
  · simp only [hj, hk, ↓reduceDIte, s16Inner, h0l, h0r, add_zero]
    have hne : j ≠ k := fun h => hk (h ▸ hj)
    simp [hne]
  · simp only [hj, hk, ↓reduceDIte, s16Inner, h0l, h0r, zero_add]
    have hne : j ≠ k := fun h => hj (h ▸ hk)
    simp [hne]
  · simp only [hj, hk, ↓reduceDIte, s16Inner, h0l, zero_add, octCInner_conj_conj, s8Basis_orth]
    by_cases hjk : j = k
    · subst hjk; simp [map_ofNat]
    · have hne : (⟨j.val - 8, by omega⟩ : Fin 8) ≠ ⟨k.val - 8, by omega⟩ := by
        intro h
        have hv : j.val - 8 = k.val - 8 := congr_arg Fin.val h
        exact hjk (Fin.ext (by omega))
      simp [hjk, hne]

private lemma wittProjL_coords (x : OctC) :
    wittProjL x = ((1 / 2 : ℝ) • (x.1 - Oct.oe7 * x.2), (1 / 2 : ℝ) • (x.2 + Oct.oe7 * x.1)) := by
  dsimp only [wittProjL]
  rw [← octCIMul_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← octCRSmul_eq]
  apply Prod.ext
  · change (1 / 2 : ℝ) • (x.1 + -(Oct.L Oct.oe7 x.2)) = (1 / 2 : ℝ) • (x.1 - Oct.oe7 * x.2)
    rw [Oct.L_apply, sub_eq_add_neg]
  · change (1 / 2 : ℝ) • (x.2 + Oct.L Oct.oe7 x.1) = (1 / 2 : ℝ) • (x.2 + Oct.oe7 * x.1)
    rw [Oct.L_apply]

private lemma wittProjL_s8Basis :
    wittProjL (s8Basis 0) = 0 ∧
    wittProjL (s8Basis 1) = s8Basis 1 ∧
    wittProjL (s8Basis 2) = s8Basis 2 ∧
    wittProjL (s8Basis 3) = s8Basis 3 ∧
    wittProjL (s8Basis 4) = 0 ∧
    wittProjL (s8Basis 5) = 0 ∧
    wittProjL (s8Basis 6) = 0 ∧
    wittProjL (s8Basis 7) = s8Basis 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [wittProjL_coords, s8Basis, octL_oe7];
     apply Prod.ext <;> ext <;>
       simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7] <;>
       norm_num)

private lemma wittProjL_conj_s8Basis :
    wittProjL (octCConj (s8Basis 0)) = octCConj (s8Basis 0) ∧
    wittProjL (octCConj (s8Basis 1)) = 0 ∧
    wittProjL (octCConj (s8Basis 2)) = 0 ∧
    wittProjL (octCConj (s8Basis 3)) = 0 ∧
    wittProjL (octCConj (s8Basis 4)) = octCConj (s8Basis 4) ∧
    wittProjL (octCConj (s8Basis 5)) = octCConj (s8Basis 5) ∧
    wittProjL (octCConj (s8Basis 6)) = octCConj (s8Basis 6) ∧
    wittProjL (octCConj (s8Basis 7)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [wittProjL_coords, s8Basis, octCConj, octL_oe7];
     apply Prod.ext <;> ext <;>
       simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7] <;>
       norm_num)

private noncomputable def s16T3Eig (k : Fin 16) : ℂ := match k.val with
  | 1 | 2 | 3 | 7 => -(1 / 2 : ℂ)
  | 8 | 12 | 13 | 14 => (1 / 2 : ℂ)
  | _ => 0

private noncomputable def s16QEig (k : Fin 16) : ℂ := match k.val with
  | 0 | 8 => 0
  | 1 | 2 | 3 => -(1 / 3 : ℂ)
  | 4 | 5 | 6 => -(2 / 3 : ℂ)
  | 7 => (-1 : ℂ)
  | 9 | 10 | 11 => (1 / 3 : ℂ)
  | 12 | 13 | 14 => (2 / 3 : ℂ)
  | _ => (1 : ℂ)

private noncomputable def s16Tc3Eig (k : Fin 16) : ℂ := match k.val with
  | 1 | 5 | 10 | 12 => (1 / 2 : ℂ)
  | 2 | 4 | 9 | 13 => -(1 / 2 : ℂ)
  | _ => 0

private lemma s16Basis_eigen_t3_q_y_tc3 :
    ∀ k : Fin 16,
      su2L3 (s16Basis k) = s16T3Eig k • s16Basis k ∧
      cl6Charge16 (s16Basis k) = s16QEig k • s16Basis k ∧
      cl6Hypercharge16 (s16Basis k) = (s16QEig k - s16T3Eig k) • s16Basis k ∧
      su3Gen16 2 (s16Basis k) = s16Tc3Eig k • s16Basis k := by
  have hP := wittProjL_s8Basis
  have hPc := wittProjL_conj_s8Basis
  have h0 : ((0 : Oct), (0 : Oct)) = (0 : OctC) := rfl
  have hN0 : wittN (s8Basis 0) = (0 : ℂ) • s8Basis 0 := by
    simp [wittN, s8Basis, wittNum_eval_low.1, octCAdd_eq, h0]
  have hN1 : wittN (s8Basis 1) = (1 : ℂ) • s8Basis 1 := by
    simp [wittN, s8Basis, wittNum_eval_low.2.1, octCAdd_eq, h0]
  have hN2 : wittN (s8Basis 2) = (1 : ℂ) • s8Basis 2 := by
    simp [wittN, s8Basis, wittNum_eval_low.2.2.1, octCAdd_eq, h0]
  have hN3 : wittN (s8Basis 3) = (1 : ℂ) • s8Basis 3 := by
    simp [wittN, s8Basis, wittNum_eval_low.2.2.2, octCAdd_eq, h0]
  have hN4 : wittN (s8Basis 4) = (2 : ℂ) • s8Basis 4 := by
    simp only [wittN, s8Basis, wittNum_eval_high.1, octCAdd_eq, h0, zero_add]; module
  have hN5 : wittN (s8Basis 5) = (2 : ℂ) • s8Basis 5 := by
    simp only [wittN, s8Basis, wittNum_eval_high.2.1, octCAdd_eq, h0, add_zero]; module
  have hN6 : wittN (s8Basis 6) = (2 : ℂ) • s8Basis 6 := by
    simp only [wittN, s8Basis, wittNum_eval_high.2.2.1, octCAdd_eq, h0, add_zero]; module
  have hN7 : wittN (s8Basis 7) = (3 : ℂ) • s8Basis 7 := by
    simp only [wittN, s8Basis, wittNum_eval_high.2.2.2, octCAdd_eq]; module
  have hT30 : su3Gen 2 (s8Basis 0) = (0 : ℂ) • s8Basis 0 := by
    rw [su3Gen_two_eq_wittT3]; simp [wittT3, s8Basis, wittNum_eval_low.1, octCSub_eq, octCRSmul_eq, h0]
  have hT31 : su3Gen 2 (s8Basis 1) = (1 / 2 : ℂ) • s8Basis 1 := by
    rw [su3Gen_two_eq_wittT3]
    simp only [wittT3, s8Basis, wittNum_eval_low.2.1, octCSub_eq, octCRSmul_eq, h0, sub_zero]
    push_cast; rfl
  have hT32 : su3Gen 2 (s8Basis 2) = (-(1 / 2 : ℂ)) • s8Basis 2 := by
    rw [su3Gen_two_eq_wittT3]
    simp only [wittT3, s8Basis, wittNum_eval_low.2.2.1, octCSub_eq, octCRSmul_eq, h0, zero_sub]
    push_cast; module
  have hT33 : su3Gen 2 (s8Basis 3) = (0 : ℂ) • s8Basis 3 := by
    rw [su3Gen_two_eq_wittT3]; simp [wittT3, s8Basis, wittNum_eval_low.2.2.2, octCSub_eq, octCRSmul_eq, h0]
  have hT34 : su3Gen 2 (s8Basis 4) = (-(1 / 2 : ℂ)) • s8Basis 4 := by
    rw [su3Gen_two_eq_wittT3]
    simp only [wittT3, s8Basis, wittNum_eval_high.1, octCSub_eq, octCRSmul_eq, h0, zero_sub]
    push_cast; module
  have hT35 : su3Gen 2 (s8Basis 5) = (1 / 2 : ℂ) • s8Basis 5 := by
    rw [su3Gen_two_eq_wittT3]
    simp only [wittT3, s8Basis, wittNum_eval_high.2.1, octCSub_eq, octCRSmul_eq, h0, sub_zero]
    push_cast; rfl
  have hT36 : su3Gen 2 (s8Basis 6) = (0 : ℂ) • s8Basis 6 := by
    rw [su3Gen_two_eq_wittT3]; simp [wittT3, s8Basis, wittNum_eval_high.2.2.1, octCSub_eq, octCRSmul_eq]
  have hT37 : su3Gen 2 (s8Basis 7) = (0 : ℂ) • s8Basis 7 := by
    rw [su3Gen_two_eq_wittT3]; simp [wittT3, s8Basis, wittNum_eval_high.2.2.2, octCSub_eq, octCRSmul_eq]
  have hconjN : ∀ (x : OctC) (n : ℂ), wittN x = n • x →
      wittConjN (octCConj x) = starRingEnd ℂ n • octCConj x := by
    intro x n hx
    simp only [wittConjN, octCConj_inv, hx, octCConj_smul]
  have hbarT3 : ∀ (x : OctC) (c : ℂ), su3Gen 2 x = c • x →
      su3GenBar 2 (octCConj x) = (-starRingEnd ℂ c) • octCConj x := by
    intro x c hx
    simp only [su3GenBar, octCConj_inv, hx, octCConj_smul, neg_smul]
  have hN0_zero : wittN 0 = 0 := wittN_zero_and_smul.1
  have hConjN0 : wittConjN 0 = 0 := by
    simp only [wittConjN, show octCConj 0 = 0 by apply Prod.ext <;> simp [octCConj], hN0_zero]
  have hsu30 : su3Gen 2 0 = 0 := by
    have h := wittRep_smul (gellMannT 2) 0 0
    simpa [su3Gen] using h
  have hsu3bar0 : su3GenBar 2 0 = 0 := by
    rw [su3GenBar_eq_su3Gen]; exact hsu30
  have hstep : ∀ k : Fin 16,
      su2L3 (s16Basis k) = s16T3Eig k • s16Basis k →
      cl6Charge16 (s16Basis k) = s16QEig k • s16Basis k →
      su3Gen16 2 (s16Basis k) = s16Tc3Eig k • s16Basis k →
      su2L3 (s16Basis k) = s16T3Eig k • s16Basis k ∧
      cl6Charge16 (s16Basis k) = s16QEig k • s16Basis k ∧
      cl6Hypercharge16 (s16Basis k) = (s16QEig k - s16T3Eig k) • s16Basis k ∧
      su3Gen16 2 (s16Basis k) = s16Tc3Eig k • s16Basis k := by
    intro k h1 h2 h3
    refine ⟨h1, h2, ?_, h3⟩
    rw [cl6Hypercharge16, h2, h1, sub_smul]
  intro k
  apply hstep k
  · fin_cases k <;>
      (dsimp only [su2L3, s16Basis, s16T3Eig];
       simp only [wittProjL_zero, hP, hPc, Prod.smul_mk, smul_zero])
    all_goals (apply Prod.ext <;> module)
  · fin_cases k <;>
      (dsimp only [cl6Charge16, s16Basis, s16QEig];
       simp only [octCRSmul_eq, hN0_zero, hConjN0,
         hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN7,
         hconjN _ _ hN0, hconjN _ _ hN1, hconjN _ _ hN2, hconjN _ _ hN3,
         hconjN _ _ hN4, hconjN _ _ hN5, hconjN _ _ hN6, hconjN _ _ hN7,
         Prod.smul_mk, smul_zero, map_zero, map_one, map_ofNat])
    all_goals (push_cast; apply Prod.ext <;> module)
  · fin_cases k <;>
      (dsimp only [su3Gen16, s16Basis, s16Tc3Eig];
       simp only [hsu30, hsu3bar0,
         hT30, hT31, hT32, hT33, hT34, hT35, hT36, hT37,
         hbarT3 _ _ hT30, hbarT3 _ _ hT31, hbarT3 _ _ hT32, hbarT3 _ _ hT33,
         hbarT3 _ _ hT34, hbarT3 _ _ hT35, hbarT3 _ _ hT36, hbarT3 _ _ hT37,
         Prod.smul_mk, smul_zero, map_zero, map_one, map_ofNat, map_neg, map_div₀])
    all_goals (apply Prod.ext <;> module)

/-- **Explicit 16-State `S₁₆ = S ⊕ S̄` Chiral Electroweak `SU(3)_c × SU(2)_L × U(1)_Y` Action,
Commutation Relations, `su(2)_L` Lie Algebra, Weinberg Trace & All Four Local Anomalies
(`thm:cho_one_gen`, `thm:anomaly_charge_quant`, `thm:mirror_free_3gen_weinberg`)**:
On the full 16-complex-dimensional one-generation space `S₁₆ = OctC × OctC` with color generators
`T_c^A = su3Gen16 A`, `ℤ₂`-graded chiral `SU(2)_L` generators `(T_L^1, T_L^2, T_L^3)`, electric
charge `Q = cl6Charge16` (`-N/3` on `S`, `+N̄/3` on `S̄`), and weak hypercharge `Y = Q - T_L^3`:
1. Exact global commutation on ALL `xy ∈ S₁₆`:
   `[T_c^A, T_L^a] = 0`, `[T_c^A, Y] = 0`, `[T_L^a, Y] = 0`;
2. Exact `su(2)_L` Lie algebra on ALL `xy ∈ S₁₆`:
   `[T_L^1, T_L^2] = i T_L^3`, `[T_L^2, T_L^3] = i T_L^1`, `[T_L^3, T_L^1] = i T_L^2`;
3. Exact Gell-Mann--Nishijima relation `Q = T_L^3 + Y` on ALL `xy ∈ S₁₆`;
4. Exact chiral projection: `T_L^a` annihilates every state in `S_even ⊕ S̄_odd` (`ν_R^c, u_R^c, d_R^c, e_R^c`)
   while `T_L^+ = T_L^1 + i T_L^2` maps `S_odd = {d_L, e_L}` directly onto `S̄_even = {u_L, ν_L}`;
5. Exact orthogonality of the 16 explicit Witt basis states (`⟨b_j, b_k⟩ = 2 δ_{jk}`);
6. Exact basis-evaluated operator traces on `S₁₆`:
   - `Tr(T_L^3²) = 2`, `Tr(Y²) = 10/3`, `Tr(Q²) = 16/3`, `Tr(T_L^3²) / Tr(Q²) = 3/8`;
   - All 4 local chiral anomalies vanish identically:
     `Tr(Y) = 0`, `Tr(Y³) = 0`, `Tr(T_L^3² Y) = 0`, `Tr(T_c^3² Y) = 0`! -/
theorem cl6_s16_chiral_electroweak_action :
    -- (1) Exact `[T_c^A, T_L^a] = 0`, `[T_c^A, Y] = 0`, `[T_L^a, Y] = 0` on all of `S₁₆`:
    (∀ A : Fin 8, ∀ a : Fin 3, ∀ xy : OctC × OctC,
      su3Gen16 A (su2Gen16 a xy) = su2Gen16 a (su3Gen16 A xy)) ∧
    (∀ A : Fin 8, ∀ xy : OctC × OctC,
      su3Gen16 A (cl6Hypercharge16 xy) = cl6Hypercharge16 (su3Gen16 A xy)) ∧
    (∀ a : Fin 3, ∀ xy : OctC × OctC,
      su2Gen16 a (cl6Hypercharge16 xy) = cl6Hypercharge16 (su2Gen16 a xy)) ∧
    -- (2) Exact `su(2)_L` Lie brackets `[T_L^1, T_L^2] = i T_L^3` (and cyclic) on all of `S₁₆`:
    (∀ xy : OctC × OctC,
      (su2L1 (su2L2 xy) - su2L2 (su2L1 xy) = Complex.I • su2L3 xy) ∧
      (su2L2 (su2L3 xy) - su2L3 (su2L2 xy) = Complex.I • su2L1 xy) ∧
      (su2L3 (su2L1 xy) - su2L1 (su2L3 xy) = Complex.I • su2L2 xy)) ∧
    -- (3) Exact Gell-Mann--Nishijima relation `Q = T_L^3 + Y` on all of `S₁₆`:
    (∀ xy : OctC × OctC, cl6Charge16 xy = su2L3 xy + cl6Hypercharge16 xy) ∧
    -- (4) Exact `SU(2)_L` annihilation on `S_even ⊕ S̄_odd` and doublet raising `S_odd → S̄_even`:
    ((∀ a : Fin 3,
        su2Gen16 a (s16Basis 0) = 0 ∧ su2Gen16 a (s16Basis 4) = 0 ∧
        su2Gen16 a (s16Basis 5) = 0 ∧ su2Gen16 a (s16Basis 6) = 0 ∧
        su2Gen16 a (s16Basis 9) = 0 ∧ su2Gen16 a (s16Basis 10) = 0 ∧
        su2Gen16 a (s16Basis 11) = 0 ∧ su2Gen16 a (s16Basis 15) = 0) ∧
     (let TLplus := fun xy => su2L1 xy + Complex.I • su2L2 xy
      TLplus (s16Basis 1) = Complex.I • s16Basis 12 ∧
      TLplus (s16Basis 2) = Complex.I • s16Basis 13 ∧
      TLplus (s16Basis 3) = Complex.I • s16Basis 14 ∧
      TLplus (s16Basis 7) = (-Complex.I) • s16Basis 8)) ∧
    -- (5) Exact orthogonality of all 16 Witt basis states (`⟨b_j, b_k⟩ = 2 δ_{jk}`):
    (∀ j k : Fin 16, s16Inner (s16Basis j) (s16Basis k) = if j = k then 2 else 0) ∧
    -- (6) Exact electroweak traces and all 4 local chiral anomalies on `S₁₆`:
    (s16Trace (fun xy => su2L3 (su2L3 xy)) = 2 ∧
     s16Trace (fun xy => cl6Hypercharge16 (cl6Hypercharge16 xy)) = 10 / 3 ∧
     s16Trace (fun xy => cl6Charge16 (cl6Charge16 xy)) = 16 / 3 ∧
     s16Trace (fun xy => su2L3 (su2L3 xy)) / s16Trace (fun xy => cl6Charge16 (cl6Charge16 xy)) = 3 / 8 ∧
     s16Trace cl6Hypercharge16 = 0 ∧
     s16Trace (fun xy => cl6Hypercharge16 (cl6Hypercharge16 (cl6Hypercharge16 xy))) = 0 ∧
     s16Trace (fun xy => su2L3 (su2L3 (cl6Hypercharge16 xy))) = 0 ∧
     s16Trace (fun xy => su3Gen16 2 (su3Gen16 2 (cl6Hypercharge16 xy))) = 0) := by
  have hsu3_add : ∀ (A : Fin 8) (x y : OctC), su3Gen A (x + y) = su3Gen A x + su3Gen A y :=
    fun A x y => wittRep_add (gellMannT A) x y
  have hsu3_sub : ∀ (A : Fin 8) (x y : OctC), su3Gen A (x - y) = su3Gen A x - su3Gen A y := by
    intro A x y
    have hneg : su3Gen A (-y) = -su3Gen A y := by
      simpa [su3Gen] using wittRep_smul (gellMannT A) (-1) y
    rw [sub_eq_add_neg, hsu3_add, hneg, ← sub_eq_add_neg]
  have hsu3_smul : ∀ (A : Fin 8) (z : ℂ) (x : OctC), su3Gen A (z • x) = z • su3Gen A x :=
    fun A z x => wittRep_smul (gellMannT A) z x
  have hsu3_P : ∀ (A : Fin 8) (x : OctC), su3Gen A (wittProjL x) = wittProjL (su3Gen A x) :=
    fun A x => wittProjL_comm_wittRep (gellMannT A) x
  have hsu3_N : ∀ (A : Fin 8) (x : OctC), su3Gen A (wittN x) = wittN (su3Gen A x) :=
    su3_witt_generators_casimir_and_lie_algebra.2.2.2
  have hN_add : ∀ x y : OctC, wittN (x + y) = wittN x + wittN y := by
    intro x y; simpa [wittRep_one] using wittRep_add 1 x y
  have hN_sub : ∀ x y : OctC, wittN (x - y) = wittN x - wittN y := by
    intro x y
    have hneg : wittN (-y) = -wittN y := by simpa [wittRep_one] using wittRep_smul 1 (-1) y
    rw [sub_eq_add_neg, hN_add, hneg, ← sub_eq_add_neg]
  have hN_smul : ∀ (z : ℂ) (x : OctC), wittN (z • x) = z • wittN x := by
    intro z x; simpa [wittRep_one] using wittRep_smul 1 z x
  have hY_simp : ∀ xy : OctC × OctC,
      cl6Hypercharge16 xy =
        ((-(1 / 3 : ℂ)) • wittN xy.1 + (1 / 2 : ℂ) • wittProjL xy.1,
         xy.2 - (1 / 3 : ℂ) • wittN xy.2 - (1 / 2 : ℂ) • wittProjL xy.2) := by
    intro xy
    dsimp only [cl6Hypercharge16, cl6Charge16, su2L3]
    rw [octCRSmul_eq, octCRSmul_eq, wittConjN_eq]
    push_cast
    apply Prod.ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub]; module)
  have hcomm_c_L : ∀ A : Fin 8, ∀ a : Fin 3, ∀ xy : OctC × OctC,
      su3Gen16 A (su2Gen16 a xy) = su2Gen16 a (su3Gen16 A xy) := by
    intro A a xy
    fin_cases a <;>
      simp only [su2Gen16, su2L1, su2L2, su2L3, su3Gen16, su3GenBar_eq_su3Gen,
        hsu3_smul, hsu3_P]
  have hcomm_c_Y : ∀ A : Fin 8, ∀ xy : OctC × OctC,
      su3Gen16 A (cl6Hypercharge16 xy) = cl6Hypercharge16 (su3Gen16 A xy) := by
    intro A xy
    simp only [hY_simp, su3Gen16, su3GenBar_eq_su3Gen, hsu3_add, hsu3_sub, hsu3_smul,
      hsu3_N, hsu3_P]
  have hcomm_L_Y : ∀ a : Fin 3, ∀ xy : OctC × OctC,
      su2Gen16 a (cl6Hypercharge16 xy) = cl6Hypercharge16 (su2Gen16 a xy) := by
    intro a xy
    have hP_sub : ∀ u v : OctC, wittProjL (u - v) = wittProjL u - wittProjL v := by
      intro u v
      have hneg : wittProjL (-v) = -wittProjL v := by simpa using wittProjL_smul (-1) v
      rw [sub_eq_add_neg, wittProjL_add, hneg, ← sub_eq_add_neg]
    fin_cases a <;>
      (simp only [su2Gen16, su2L1, su2L2, su2L3, hY_simp, wittProjL_add, hP_sub, wittProjL_smul,
         wittProjL_idem, hN_smul, wittProjL_comm_wittN];
       apply Prod.ext <;> module)
  have hsu2_lie : ∀ xy : OctC × OctC,
      (su2L1 (su2L2 xy) - su2L2 (su2L1 xy) = Complex.I • su2L3 xy) ∧
      (su2L2 (su2L3 xy) - su2L3 (su2L2 xy) = Complex.I • su2L1 xy) ∧
      (su2L3 (su2L1 xy) - su2L1 (su2L3 xy) = Complex.I • su2L2 xy) := by
    intro xy
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine ⟨?_, ?_, ?_⟩
    · simp only [su2L1, su2L2, su2L3, wittProjL_smul, wittProjL_idem]
      apply Prod.ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]; module)
    · simp only [su2L1, su2L2, su2L3, wittProjL_smul, wittProjL_idem]
      apply Prod.ext <;> (dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]; module)
    · simp only [su2L1, su2L2, su2L3, wittProjL_smul, wittProjL_idem]
      apply Prod.ext
      · dsimp only [Prod.fst_sub, Prod.smul_fst]
        rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
        congr 1; linear_combination -(1 / 2 : ℂ) * hI2
      · dsimp only [Prod.snd_sub, Prod.smul_snd]
        rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
        congr 1; linear_combination (1 / 2 : ℂ) * hI2
  have hgmn : ∀ xy : OctC × OctC, cl6Charge16 xy = su2L3 xy + cl6Hypercharge16 xy := by
    intro xy; simp [cl6Hypercharge16]
  have hchiral :
      (∀ a : Fin 3,
        su2Gen16 a (s16Basis 0) = 0 ∧ su2Gen16 a (s16Basis 4) = 0 ∧
        su2Gen16 a (s16Basis 5) = 0 ∧ su2Gen16 a (s16Basis 6) = 0 ∧
        su2Gen16 a (s16Basis 9) = 0 ∧ su2Gen16 a (s16Basis 10) = 0 ∧
        su2Gen16 a (s16Basis 11) = 0 ∧ su2Gen16 a (s16Basis 15) = 0) ∧
      (let TLplus := fun xy => su2L1 xy + Complex.I • su2L2 xy
       TLplus (s16Basis 1) = Complex.I • s16Basis 12 ∧
       TLplus (s16Basis 2) = Complex.I • s16Basis 13 ∧
       TLplus (s16Basis 3) = Complex.I • s16Basis 14 ∧
       TLplus (s16Basis 7) = (-Complex.I) • s16Basis 8) := by
    have hP := wittProjL_s8Basis
    have hPc := wittProjL_conj_s8Basis
    refine ⟨?_, ?_⟩
    · intro a
      fin_cases a <;>
        simp [su2Gen16, su2L1, su2L2, su2L3, s16Basis, wittProjL_zero, hP, hPc]
    · intro TLplus
      have hplus : ∀ xy : OctC × OctC, TLplus xy = ((0, 0), wittProjL xy.1) := by
        intro xy
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        dsimp only [TLplus, su2L1, su2L2]
        apply Prod.ext
        · dsimp only [Prod.fst_add, Prod.smul_fst]
          rw [smul_smul, ← add_smul]
          have hc : (1 / 2 : ℂ) + Complex.I * (Complex.I / 2) = 0 := by
            linear_combination (1 / 2 : ℂ) * hI2
          rw [hc, zero_smul]; rfl
        · dsimp only [Prod.snd_add, Prod.smul_snd]
          rw [smul_smul, ← add_smul]
          have hc : (1 / 2 : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
            linear_combination -(1 / 2 : ℂ) * hI2
          rw [hc, one_smul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hplus]
        change ((0, 0), wittProjL (s8Basis 1)) = Complex.I • ((0 : OctC), octCConj (s8Basis 4))
        rw [hP.2.1]; apply Prod.ext
        · dsimp only [Prod.smul_fst]; rw [smul_zero]; rfl
        · dsimp only [Prod.smul_snd]; rw [← octCIMul_eq]
          apply Prod.ext <;> ext <;> simp [octCIMul, s8Basis, octCConj, Oct.oe1, Oct.oe6]
      · rw [hplus]
        change ((0, 0), wittProjL (s8Basis 2)) = Complex.I • ((0 : OctC), octCConj (s8Basis 5))
        rw [hP.2.2.1]; apply Prod.ext
        · dsimp only [Prod.smul_fst]; rw [smul_zero]; rfl
        · dsimp only [Prod.smul_snd]; rw [← octCIMul_eq]
          apply Prod.ext <;> ext <;> simp [octCIMul, s8Basis, octCConj, Oct.oe2, Oct.oe5]
      · rw [hplus]
        change ((0, 0), wittProjL (s8Basis 3)) = Complex.I • ((0 : OctC), octCConj (s8Basis 6))
        rw [hP.2.2.2.1]; apply Prod.ext
        · dsimp only [Prod.smul_fst]; rw [smul_zero]; rfl
        · dsimp only [Prod.smul_snd]; rw [← octCIMul_eq]
          apply Prod.ext <;> ext <;> simp [octCIMul, s8Basis, octCConj, Oct.oe3, Oct.oe4]
      · rw [hplus]
        change ((0, 0), wittProjL (s8Basis 7)) = (-Complex.I) • ((0 : OctC), octCConj (s8Basis 0))
        rw [hP.2.2.2.2.2.2.2]; apply Prod.ext
        · dsimp only [Prod.smul_fst]; rw [smul_zero]; rfl
        · dsimp only [Prod.smul_snd]; rw [neg_smul, ← octCIMul_eq]
          apply Prod.ext <;> ext <;> simp [octCIMul, s8Basis, octCConj, Oct.oe7]
  -- Exact operator traces via eigenvector decomposition on `s16Basis`:
  have htr_diag : ∀ (Op : (OctC × OctC) → (OctC × OctC)) (eig : Fin 16 → ℂ),
      (∀ k : Fin 16, Op (s16Basis k) = eig k • s16Basis k) →
      s16Trace Op = ∑ k : Fin 16, eig k := by
    intro Op eig heig
    dsimp only [s16Trace]
    have hterm : ∀ k : Fin 16, s16Inner (s16Basis k) (Op (s16Basis k)) = eig k * 2 := by
      intro k
      rw [heig k, s16Inner_smul_right, s16Basis_orth k k]
      simp
    simp only [hterm, ← Finset.sum_mul]
    ring
  have hsum16 : ∀ f : Fin 16 → ℂ,
      (∑ k : Fin 16, f k) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
      (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) = _
    ring
  have heig := s16Basis_eigen_t3_q_y_tc3
  have hsu2L3_smul : ∀ (z : ℂ) (xy : OctC × OctC), su2L3 (z • xy) = z • su2L3 xy := by
    intro z xy
    simp only [su2L3, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, wittProjL_smul]
    apply Prod.ext <;> module
  have hQ_smul : ∀ (z : ℂ) (xy : OctC × OctC), cl6Charge16 (z • xy) = z • cl6Charge16 xy := by
    intro z xy
    simp only [cl6Charge16, octCRSmul_eq, wittConjN_eq, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_mk, hN_smul]
    push_cast
    apply Prod.ext <;> module
  have hY_smul : ∀ (z : ℂ) (xy : OctC × OctC),
      cl6Hypercharge16 (z • xy) = z • cl6Hypercharge16 xy := by
    intro z xy
    rw [cl6Hypercharge16, hQ_smul, hsu2L3_smul, ← smul_sub]; rfl
  have hTc3_smul : ∀ (z : ℂ) (xy : OctC × OctC), su3Gen16 2 (z • xy) = z • su3Gen16 2 xy := by
    intro z xy
    simp only [su3Gen16, su3GenBar_eq_su3Gen, Prod.smul_fst, Prod.smul_snd, hsu3_smul]
    rfl
  have htrT32 : s16Trace (fun xy => su2L3 (su2L3 xy)) = 2 := by
    rw [htr_diag _ (fun k => s16T3Eig k * s16T3Eig k) (fun k => by
      rw [(heig k).1, hsu2L3_smul, (heig k).1, smul_smul])]
    rw [hsum16]; simp only [s16T3Eig]; norm_num
  have htrY2 : s16Trace (fun xy => cl6Hypercharge16 (cl6Hypercharge16 xy)) = 10 / 3 := by
    rw [htr_diag _ (fun k => (s16QEig k - s16T3Eig k) * (s16QEig k - s16T3Eig k)) (fun k => by
      rw [(heig k).2.2.1, hY_smul, (heig k).2.2.1, smul_smul])]
    rw [hsum16]; simp only [s16QEig, s16T3Eig]; norm_num
  have htrQ2 : s16Trace (fun xy => cl6Charge16 (cl6Charge16 xy)) = 16 / 3 := by
    rw [htr_diag _ (fun k => s16QEig k * s16QEig k) (fun k => by
      rw [(heig k).2.1, hQ_smul, (heig k).2.1, smul_smul])]
    rw [hsum16]; simp only [s16QEig]; norm_num
  have htrY : s16Trace cl6Hypercharge16 = 0 := by
    rw [htr_diag _ (fun k => s16QEig k - s16T3Eig k) (fun k => (heig k).2.2.1)]
    rw [hsum16]; simp only [s16QEig, s16T3Eig]; norm_num
  have htrY3 : s16Trace (fun xy => cl6Hypercharge16 (cl6Hypercharge16 (cl6Hypercharge16 xy))) = 0 := by
    rw [htr_diag _ (fun k => (s16QEig k - s16T3Eig k) * (s16QEig k - s16T3Eig k) * (s16QEig k - s16T3Eig k)) (fun k => by
      rw [(heig k).2.2.1, hY_smul, (heig k).2.2.1, smul_smul, hY_smul, (heig k).2.2.1, smul_smul])]
    rw [hsum16]; simp only [s16QEig, s16T3Eig]; norm_num
  have htrT32Y : s16Trace (fun xy => su2L3 (su2L3 (cl6Hypercharge16 xy))) = 0 := by
    rw [htr_diag _ (fun k => (s16QEig k - s16T3Eig k) * s16T3Eig k * s16T3Eig k) (fun k => by
      rw [(heig k).2.2.1, hsu2L3_smul, (heig k).1, smul_smul, hsu2L3_smul, (heig k).1, smul_smul])]
    rw [hsum16]; simp only [s16QEig, s16T3Eig]; norm_num
  have htrTc32Y : s16Trace (fun xy => su3Gen16 2 (su3Gen16 2 (cl6Hypercharge16 xy))) = 0 := by
    rw [htr_diag _ (fun k => (s16QEig k - s16T3Eig k) * s16Tc3Eig k * s16Tc3Eig k) (fun k => by
      rw [(heig k).2.2.1, hTc3_smul, (heig k).2.2.2, smul_smul, hTc3_smul, (heig k).2.2.2, smul_smul])]
    rw [hsum16]; simp only [s16QEig, s16T3Eig, s16Tc3Eig]; norm_num
  refine ⟨hcomm_c_L, hcomm_c_Y, hcomm_L_Y, hsu2_lie, hgmn, hchiral, s16Basis_orth,
    htrT32, htrY2, htrQ2, ?_, htrY, htrY3, htrT32Y, htrTc32Y⟩
  rw [htrT32, htrQ2]; norm_num

end SGM.Particle

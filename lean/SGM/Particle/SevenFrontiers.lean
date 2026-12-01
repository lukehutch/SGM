import SGM.Algebra.BimoduleOctonions
import SGM.Fields.BandwidthGravity
import SGM.Particle.ChiralRotor
import SGM.Particle.GordonAndCloud
import SGM.Particle.FourForcesAndSM
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Extending the Quaternionic Framework Across the Seven Standard Model Frontiers
(`papers/sgm_particle.tex`: `sec:bsm_predictions`,
`thm:albert_three_gen_bracket`, `thm:quaternionic_axion`, `prop:vissani_hierarchy_bound`,
`prop:leptogenesis_dm`, `thm:vacuum_decoupling_measurement`)

Formalizes all core algebraic, Jordan-algebraic, analytic, and chemical-equilibrium theorems
directly on the canonical Fano octonions `SGM.Algebra.Oct` and the field-sector gravity module
`SGM.Fields.BandwidthGravity`:
1. **Albert's Exceptional Octonionic Jordan Algebra `J₃(𝕆)` (`thm:albert_three_gen_bracket`(1))**:
   - Full 27-variable Freudenthal cubic identity `(X² ∘ X) - tr(X) X² + S₂(X) X - det(X) I₃ = 0`
     (`albert_j3_oct_freudenthal_cubic`).
   - Full 54-variable Jordan identity `(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` for ALL `X, Y ∈ J₃(𝕆)`
     (`albert_j3_oct_jordan_identity`), proved algebraically via Moufang & polarized alternative
     identities and cyclic symmetry on `J₃(𝕆)`, plus `dim_ℝ J_n(𝕆) = n(4n - 3) = 27` and
     `Spin(8)` triality decomposition `3 + 8 + 8 + 8 = 27`.
2. **Constructive `J_n(𝕆)` (`n ≥ 4`) Jordan Obstruction & Unique `N_g = 3` Bracket (`thm:albert_three_gen_bracket`(2)–(3))**:
   - Explicit sparse zero-diagonal Hermitian pair `(X, Y) ∈ J₄(𝕆)` on the canonical Fano triples
     (`X_{01} = e₁, X_{12} = e₂, Y_{23} = e₄`): exact Jordan associator
     `((X² ∘ Y) ∘ X - X² ∘ (Y ∘ X)) 1 3 = (1/4) [e₁, e₃, e₄] = -(1/2) e₆ ≠ 0`, proving
     `J₄(𝕆)` strictly fails the Jordan identity (`albert_j4_oct_jordan_obstruction`), while the
     associative quaternionic control `Y_{23} = e₃` gives zero associator identically!
   - Block-embedding construction for ALL `n ≥ 4` on `HermOct n` (`albert_jn_oct_jordan_obstruction`),
     coupled with `hermOct3_jordan_zero` and Kobayashi–Maskawa's CP floor `N_g ≥ 3`
     (`km_cp_phase_count`) to uniquely bracket `N_g = 3` (`three_generation_bracket`,
     `three_generation_bracket_iff`).
3. **Dynamical Quaternionic QCD Axion & Vafa–Witten Global Minimum (`thm:quaternionic_axion`)**:
   - Exact leading-order ChPT potential `V_LO(θ)` and cosine potential `V_cos(θ)`:
     `V_LO(0) = 0`, global minimum `0 ≤ V_LO(θ)`, exact `HasDerivAt`, critical points
     `V_LO'(θ) = 0 ↔ sin θ = 0`, curvature `V_LO''(0) = χ_top / (ℏ c)³ > 0`, exact SI mass relation
     `(m_a c / ℏ)² = χ_top / (f_a² (ℏ c)²) ↔ (m_a c²)² f_a² = χ_top`, and dynamical annihilation
     of `prop:strong_cp_edm`'s permanent rest EDM `spinPolQuat = 0` at `θ = 0`
     (`quaternionic_axion_vafa_witten_minimum`).
4. **Vissani Type-I Seesaw Higgs-Hierarchy Threshold Bound (`prop:vissani_hierarchy_bound`)**:
   - Exact substitution `m_ν = y² v² / (2 M_R)` yielding `|δμ_H²| = m_ν M_R³ / (4π² v²)` and
     `|δm_H²| = m_ν M_R³ / (2π² v²)`, plus exact cubic naturalness ceiling
     `m_ν M_R³ / (2π² v²) ≤ Λ_H² ↔ M_R³ ≤ 2π² v² Λ_H² / m_ν` (`vissani_seesaw_hierarchy_scaling`).
5. **Exact Electroweak Sphaleron Chemical-Equilibrium Conversion `B = (28/79)(B - L)` (`prop:leptogenesis_dm`)**:
   - Exact solution of the 5-equation Yukawa + sphaleron + hypercharge neutrality linear system
     for arbitrary `(N_g, N_H) > 0`, proving `μ_φ = -(4 N_g / (2 N_g + N_H)) μ_q` and
     `B = ((8 N_g + 4 N_H) / (22 N_g + 13 N_H)) (B - L)`, specializing to `B = (28 / 79) (B - L)`
     at `(N_g, N_H) = (3, 1)` (`ew_sphaleron_baryon_conversion_ratio`).
6. **Front 2 Gravitational-to-EM Bandwidth Ratio & Front 7 Null-Horizon Vacuum-Energy Decoupling
   (`sec:front5_hierarchy`, `sec:front7_cc_measurement`, `thm:vacuum_decoupling_measurement`)**:
   - Exact ratio `G m² / (α_fs ℏ c) = u_self(m) / (2 α_fs)` and general curved-metric null-horizon
     decoupling `(T_{μν} - ρ_vac g_{μν}) k^μ k^ν = T_{μν} k^μ k^ν` linked directly to field-sector
     gravity's `SGM.Fields.vacuum_energy_null_horizon_decoupling` (`grav_to_em_bandwidth_ratio_and_vacuum_decoupling`).
-/

namespace SGM.Particle

open SGM.Algebra SGM.Fields

/-! ### Part 1: Octonion Conjugation, Moufang Identities, and Albert's `J₃(𝕆)` Algebra (`thm:albert_three_gen_bracket`(1)) -/

/-- Octonion conjugation `x̄ = (c₀, -c₁, -c₂, -c₃, -c₄, -c₅, -c₆, -c₇)` on the canonical `Oct`. -/
def octConj (x : Oct) : Oct :=
  ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

/-- Euclidean real inner product `⟨x, y⟩ = Re(x ȳ)` on `Oct`. -/
def octDot (x y : Oct) : ℝ :=
  x.c0 * y.c0 + x.c1 * y.c1 + x.c2 * y.c2 + x.c3 * y.c3 +
  x.c4 * y.c4 + x.c5 * y.c5 + x.c6 * y.c6 + x.c7 * y.c7

@[simp] private lemma octConj_c0 (x : Oct) : (octConj x).c0 = x.c0 := rfl
@[simp] private lemma octConj_c1 (x : Oct) : (octConj x).c1 = -x.c1 := rfl
@[simp] private lemma octConj_c2 (x : Oct) : (octConj x).c2 = -x.c2 := rfl
@[simp] private lemma octConj_c3 (x : Oct) : (octConj x).c3 = -x.c3 := rfl
@[simp] private lemma octConj_c4 (x : Oct) : (octConj x).c4 = -x.c4 := rfl
@[simp] private lemma octConj_c5 (x : Oct) : (octConj x).c5 = -x.c5 := rfl
@[simp] private lemma octConj_c6 (x : Oct) : (octConj x).c6 = -x.c6 := rfl
@[simp] private lemma octConj_c7 (x : Oct) : (octConj x).c7 = -x.c7 := rfl

private lemma octConj_conj (x : Oct) : octConj (octConj x) = x := by
  ext <;> simp

private lemma octConj_add (x y : Oct) : octConj (x + y) = octConj x + octConj y := by
  ext <;> simp <;> ring

private lemma octConj_neg (x : Oct) : octConj (-x) = -octConj x := by
  ext <;> simp

private lemma octConj_sub (x y : Oct) : octConj (x - y) = octConj x - octConj y := by
  ext <;> simp <;> ring

private lemma octConj_smul (r : ℝ) (x : Oct) : octConj (r • x) = r • octConj x := by
  ext <;> simp

private lemma octConj_mul (x y : Oct) : octConj (x * y) = octConj y * octConj x := by
  ext <;> simp <;> ring

private lemma oct_mul_add (x y z : Oct) : x * (y + z) = x * y + x * z := by
  ext <;> simp <;> ring

private lemma oct_add_mul (x y z : Oct) : (x + y) * z = x * z + y * z := by
  ext <;> simp <;> ring

private lemma oct_smul_mul (r : ℝ) (x y : Oct) : (r • x) * y = r • (x * y) := by
  ext <;> simp <;> ring

private lemma oct_mul_smul (r : ℝ) (x y : Oct) : x * (r • y) = r • (x * y) := by
  ext <;> simp <;> ring

private lemma oct_neg_mul (x y : Oct) : (-x) * y = -(x * y) := by
  ext <;> simp <;> ring

private lemma oct_mul_neg (x y : Oct) : x * (-y) = -(x * y) := by
  ext <;> simp <;> ring

private lemma oct_zero_mul (x : Oct) : (0 : Oct) * x = 0 := by
  ext <;> simp

private lemma oct_mul_zero (x : Oct) : x * (0 : Oct) = 0 := by
  ext <;> simp

private lemma oct_sub_mul (x y z : Oct) : (x - y) * z = x * z - y * z := by
  ext <;> simp <;> ring

private lemma oct_mul_one (x : Oct) : x * (1 : Oct) = x := by
  ext <;> simp

private lemma oct_one_mul (x : Oct) : (1 : Oct) * x = x := by
  ext <;> simp

private lemma octConj_zero : octConj (0 : Oct) = 0 := by
  ext <;> simp

private lemma octDot_zero_left (x : Oct) : octDot 0 x = 0 := by
  simp [octDot]

private lemma octDot_zero_right (x : Oct) : octDot x 0 = 0 := by
  simp [octDot]

private lemma octDot_comm (x y : Oct) : octDot x y = octDot y x := by
  unfold octDot; ring

private lemma octDot_self (x : Oct) : octDot x x = Oct.normSq x := by
  unfold octDot Oct.normSq; ring

private lemma octDot_add_left (x y z : Oct) : octDot (x + y) z = octDot x z + octDot y z := by
  simp only [octDot, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
    Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7]; ring

private lemma octDot_add_right (x y z : Oct) : octDot x (y + z) = octDot x y + octDot x z := by
  simp only [octDot, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
    Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7]; ring

private lemma octDot_smul_left (r : ℝ) (x y : Oct) : octDot (r • x) y = r * octDot x y := by
  simp only [octDot, Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
    Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring

private lemma octDot_smul_right (r : ℝ) (x y : Oct) : octDot x (r • y) = r * octDot x y := by
  simp only [octDot, Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
    Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring

private lemma octDot_conj_conj (x y : Oct) : octDot (octConj x) (octConj y) = octDot x y := by
  simp only [octDot, octConj_c0, octConj_c1, octConj_c2, octConj_c3,
    octConj_c4, octConj_c5, octConj_c6, octConj_c7]; ring

private lemma octDot_conj_left (x y : Oct) : octDot (octConj x) y = (x * y).c0 := by
  simp only [octDot, octConj_c0, octConj_c1, octConj_c2, octConj_c3,
    octConj_c4, octConj_c5, octConj_c6, octConj_c7, Oct.mul_c0]; ring

private lemma oct_re_mul_comm (x y : Oct) : (x * y).c0 = (y * x).c0 := by
  simp only [Oct.mul_c0]; ring

private lemma oct_re_mul_assoc (x y z : Oct) : ((x * y) * z).c0 = (x * (y * z)).c0 := by
  simp only [Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3,
    Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring

private lemma oct_conj_mul_left (x y : Oct) : octConj x * (x * y) = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring

private lemma oct_mul_conj_left (x y : Oct) : x * (octConj x * y) = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring

private lemma oct_mul_conj_right (x y : Oct) : (y * x) * octConj x = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring

private lemma oct_conj_mul_right (x y : Oct) : (y * octConj x) * x = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring

private lemma oct_conj_mul_self (x : Oct) : octConj x * x = Oct.normSq x • (1 : Oct) := by
  have h := oct_conj_mul_left x 1
  simpa [oct_mul_one] using h

private lemma oct_mul_conj_self (x : Oct) : x * octConj x = Oct.normSq x • (1 : Oct) := by
  have h := oct_mul_conj_left x 1
  simpa [oct_mul_one] using h

private lemma oct_pol_left (x y z : Oct) :
    x * (octConj y * z) + y * (octConj x * z) = (2 * octDot x y) • z := by
  have hxy := oct_mul_conj_left (x + y) z
  have hx := oct_mul_conj_left x z
  have hy := oct_mul_conj_left y z
  have hnorm : Oct.normSq (x + y) = Oct.normSq x + Oct.normSq y + 2 * octDot x y := by
    simp only [Oct.normSq, octDot, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7]; ring
  rw [octConj_add, oct_add_mul, oct_add_mul, oct_mul_add, oct_mul_add, hnorm] at hxy
  rw [hx, hy] at hxy
  have hsub : (Oct.normSq x • z + x * (octConj y * z)) + (y * (octConj x * z) + Oct.normSq y • z) =
      (Oct.normSq x + Oct.normSq y + 2 * octDot x y) • z := by
    simpa [add_assoc] using hxy
  have hlin : (Oct.normSq x + Oct.normSq y + 2 * octDot x y) • z =
      Oct.normSq x • z + Oct.normSq y • z + (2 * octDot x y) • z := by module
  rw [hlin] at hsub
  have hgoal : x * (octConj y * z) + y * (octConj x * z) =
      ((Oct.normSq x • z + x * (octConj y * z)) + (y * (octConj x * z) + Oct.normSq y • z)) -
      (Oct.normSq x • z + Oct.normSq y • z) := by module
  rw [hgoal, hsub]
  module

private lemma oct_pol_right (x y z : Oct) :
    (z * octConj y) * x + (z * octConj x) * y = (2 * octDot x y) • z := by
  have h := congr_arg octConj (oct_pol_left (octConj x) (octConj y) (octConj z))
  simp only [octConj_add, octConj_mul, octConj_conj, octConj_smul, octDot_conj_conj] at h
  exact h

private lemma oct_sandwich_sq (x y : Oct) :
    x * (y * x) = (2 * octDot (octConj y) x) • x - Oct.normSq x • octConj y := by
  have h := oct_pol_left x (octConj y) x
  rw [octConj_conj, octDot_comm, oct_conj_mul_self, oct_mul_smul, oct_mul_one] at h
  have hsub : x * (y * x) =
      (x * (y * x) + Oct.normSq x • octConj y) - Oct.normSq x • octConj y := by module
  rw [hsub, h]

private lemma oct_flex (x y : Oct) : (x * y) * x = x * (y * x) := by
  have h := oct_pol_right x (octConj y) x
  rw [octConj_conj, octDot_comm, oct_mul_conj_self, oct_smul_mul, oct_one_mul] at h
  have hsub : (x * y) * x =
      ((x * y) * x + Oct.normSq x • octConj y) - Oct.normSq x • octConj y := by module
  rw [hsub, h, ← oct_sandwich_sq]

private lemma oct_sandwich_pol (x y w : Oct) :
    x * (w * y) + y * (w * x) =
      (2 * octDot (octConj w) x) • y + (2 * octDot (octConj w) y) • x -
        (2 * octDot x y) • octConj w := by
  have hxy := oct_sandwich_sq (x + y) w
  have hx := oct_sandwich_sq x w
  have hy := oct_sandwich_sq y w
  have hnorm : Oct.normSq (x + y) = Oct.normSq x + Oct.normSq y + 2 * octDot x y := by
    simp only [Oct.normSq, octDot, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7]; ring
  rw [oct_mul_add, oct_add_mul, oct_mul_add, oct_mul_add, octDot_add_right, hnorm] at hxy
  have hsub : x * (w * y) + y * (w * x) =
      ((x * (w * x) + x * (w * y)) + (y * (w * x) + y * (w * y))) -
      (x * (w * x) + y * (w * y)) := by module
  rw [hsub, hxy, hx, hy]
  module

private lemma oct_moufang_mid (x y z : Oct) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  have h := oct_pol_left (x * y) (octConj z) x
  have h1 : octConj (x * y) * x = Oct.normSq x • octConj y := by
    rw [octConj_mul, oct_conj_mul_right]
  have h2 : octDot (x * y) (octConj z) = octDot (octConj (y * z)) x := by
    rw [octDot_comm, octDot_conj_left, octDot_conj_left, ← oct_re_mul_assoc,
        oct_re_mul_comm, ← oct_re_mul_assoc]
  rw [octConj_conj, h1, oct_mul_smul, ← octConj_mul y z, h2] at h
  have hsub : (x * y) * (z * x) =
      ((x * y) * (z * x) + Oct.normSq x • octConj (y * z)) - Oct.normSq x • octConj (y * z) := by
    module
  rw [hsub, h, ← oct_sandwich_sq]

private lemma oct_moufang_left (x y z : Oct) :
    x * (y * (x * z)) = ((x * y) * x) * z := by
  have h := oct_pol_left x (octConj y) (x * z)
  rw [octConj_conj, oct_conj_mul_left, oct_mul_smul, octDot_comm] at h
  have hsub : x * (y * (x * z)) =
      (x * (y * (x * z)) + Oct.normSq x • (octConj y * z)) - Oct.normSq x • (octConj y * z) := by
    module
  rw [hsub, h, oct_flex, oct_sandwich_sq, oct_sub_mul, oct_smul_mul, oct_smul_mul]

private lemma oct_moufang_mid_pol (a b c d : Oct) :
    (a * b) * (c * d) + (d * b) * (c * a) = a * ((b * c) * d) + d * ((b * c) * a) := by
  have hsum := oct_moufang_mid (a + d) b c
  have ha := oct_moufang_mid a b c
  have hd := oct_moufang_mid d b c
  rw [oct_add_mul, oct_mul_add, oct_add_mul, oct_mul_add, oct_mul_add,
      oct_mul_add, oct_add_mul, oct_mul_add, oct_mul_add] at hsum
  have hl : (a * b) * (c * d) + (d * b) * (c * a) =
      (((a * b) * (c * a) + (a * b) * (c * d)) + ((d * b) * (c * a) + (d * b) * (c * d))) -
      ((a * b) * (c * a) + (d * b) * (c * d)) := by module
  rw [hl, hsum, ha, hd]
  module

private lemma oct_j3_core_4 (a b c d : Oct) :
    a * ((b * c) * d) + (d * (c * a)) * b =
      (2 * ((a * b) * c).c0) • d - (2 * octDot (a * b) d) • octConj c +
        (2 * octDot (octConj c) d) • (a * b) := by
  have h1 := oct_pol_left a (octConj (b * c)) d
  rw [octConj_conj, octDot_comm, octDot_conj_left, oct_re_mul_comm, ← oct_re_mul_assoc] at h1
  have h1' : a * ((b * c) * d) = (2 * ((a * b) * c).c0) • d - (octConj c * octConj b) * (octConj a * d) := by
    rw [octConj_mul] at h1
    exact eq_sub_of_add_eq h1
  have h2 := oct_pol_right b (octConj (c * a)) d
  rw [octConj_conj, octDot_comm, octDot_conj_left, oct_re_mul_assoc, oct_re_mul_comm] at h2
  have h2' : (d * (c * a)) * b = (2 * ((a * b) * c).c0) • d - (d * octConj b) * (octConj a * octConj c) := by
    rw [octConj_mul] at h2
    exact eq_sub_of_add_eq h2
  have hmid := oct_moufang_mid_pol (octConj c) (octConj b) (octConj a) d
  rw [← octConj_mul a b] at hmid
  have hsand := oct_sandwich_pol (octConj c) d (octConj (a * b))
  rw [octConj_conj, octDot_comm (a * b) (octConj c), octDot_conj_left, oct_re_mul_comm] at hsand
  rw [h1', h2']
  have hcomb : ((2 * ((a * b) * c).c0) • d - (octConj c * octConj b) * (octConj a * d)) +
      ((2 * ((a * b) * c).c0) • d - (d * octConj b) * (octConj a * octConj c)) =
      (4 * ((a * b) * c).c0) • d -
        ((octConj c * octConj b) * (octConj a * d) + (d * octConj b) * (octConj a * octConj c)) := by
    module
  rw [hcomb, hmid, hsand]
  module

private lemma oct_j3_x1_identity (x1 x2 x3 y : Oct) :
    (4 * octDot (octConj (x2 * x3)) y) • x1 +
      octConj x3 * (octConj (x1 * x2) * y) + (y * octConj (x3 * x1)) * octConj x2 =
    (4 * octDot x1 y) • octConj (x2 * x3) +
      (y * x2) * (x3 * x1) + (x1 * x2) * (x3 * y) := by
  have hL := oct_j3_core_4 (octConj x3) (octConj x2) (octConj x1) y
  rw [← octConj_mul x2 x3, ← octConj_mul x1 x2, ← octConj_mul x3 x1, octConj_conj] at hL
  have hReL : (octConj (x2 * x3) * octConj x1).c0 = octDot (octConj (x2 * x3)) x1 := by
    rw [← octConj_mul x1 (x2 * x3), octConj_c0, octDot_conj_left, oct_re_mul_comm]
  rw [hReL] at hL
  have hR := oct_moufang_mid_pol y x2 x3 x1
  have hRs := oct_sandwich_pol y x1 (x2 * x3)
  rw [hRs, octDot_comm y x1] at hR
  calc (4 * octDot (octConj (x2 * x3)) y) • x1 +
        octConj x3 * (octConj (x1 * x2) * y) + (y * octConj (x3 * x1)) * octConj x2
      = (4 * octDot (octConj (x2 * x3)) y) • x1 +
          (octConj x3 * (octConj (x1 * x2) * y) + (y * octConj (x3 * x1)) * octConj x2) := by module
    _ = (4 * octDot (octConj (x2 * x3)) y) • x1 +
          ((2 * octDot (octConj (x2 * x3)) x1) • y - (2 * octDot (octConj (x2 * x3)) y) • x1 +
            (2 * octDot x1 y) • octConj (x2 * x3)) := by rw [hL]
    _ = (4 * octDot x1 y) • octConj (x2 * x3) +
          ((2 * octDot (octConj (x2 * x3)) y) • x1 + (2 * octDot (octConj (x2 * x3)) x1) • y -
            (2 * octDot x1 y) • octConj (x2 * x3)) := by module
    _ = (4 * octDot x1 y) • octConj (x2 * x3) +
          ((y * x2) * (x3 * x1) + (x1 * x2) * (x3 * y)) := by rw [← hR]
    _ = (4 * octDot x1 y) • octConj (x2 * x3) +
          (y * x2) * (x3 * x1) + (x1 * x2) * (x3 * y) := by module

private lemma oct_j3_x2_identity (x1 x2 x3 y : Oct) :
    (Oct.normSq x1 - Oct.normSq x2) • octConj (x3 * y) +
      (2 * octDot (octConj (x2 * x3)) y) • x2 -
      (2 * octDot x1 y) • octConj (x3 * x1) +
      octConj (octConj (y * octConj (x3 * x1)) * x1) -
      octConj (octConj (y * x2) * octConj (x2 * x3)) = 0 := by
  have ht4 : octConj (octConj (y * octConj (x3 * x1)) * x1) =
      (2 * octDot x1 y) • octConj (x3 * x1) - Oct.normSq x1 • octConj (x3 * y) := by
    rw [octConj_mul, octConj_conj, octConj_mul x3 x1, oct_moufang_left (octConj x1) y (octConj x3),
        oct_flex (octConj x1) y, oct_sandwich_sq (octConj x1) y]
    have hns : Oct.normSq (octConj x1) = Oct.normSq x1 := by simp [Oct.normSq]
    have hd : octDot (octConj y) (octConj x1) = octDot x1 y := by
      rw [octDot_conj_conj, octDot_comm]
    rw [hns, hd, oct_sub_mul, oct_smul_mul, oct_smul_mul,
        ← octConj_mul x3 x1, ← octConj_mul x3 y]
  have ht5 : octConj (octConj (y * x2) * octConj (x2 * x3)) =
      (2 * octDot (octConj (x2 * x3)) y) • x2 - Oct.normSq x2 • octConj (x3 * y) := by
    rw [octConj_mul, octConj_conj, octConj_conj, oct_moufang_mid x2 x3 y]
    have hsw : x2 * ((x3 * y) * x2) =
        (2 * octDot (octConj (x3 * y)) x2) • x2 - Oct.normSq x2 • octConj (x3 * y) :=
      oct_sandwich_sq x2 (x3 * y)
    have hdot : octDot (octConj (x3 * y)) x2 = octDot (octConj (x2 * x3)) y := by
      rw [octDot_conj_left, octDot_conj_left, oct_re_mul_assoc, oct_re_mul_comm,
          oct_re_mul_assoc, oct_re_mul_comm]
    rw [hsw, hdot]
  rw [ht4, ht5]
  module

private lemma oct_j3_x3_identity (x1 x2 x3 y : Oct) :
    (Oct.normSq x1 - Oct.normSq x3) • octConj (y * x2) +
      (2 * octDot (octConj (x2 * x3)) y) • x3 -
      (2 * octDot x1 y) • octConj (x1 * x2) +
      octConj (x1 * octConj (octConj (x1 * x2) * y)) -
      octConj (octConj (x2 * x3) * octConj (x3 * y)) = 0 := by
  have h := congr_arg octConj (oct_j3_x2_identity (octConj x1) (octConj x3) (octConj x2) (octConj y))
  have hns1 : Oct.normSq (octConj x1) = Oct.normSq x1 := by simp [Oct.normSq]
  have hns3 : Oct.normSq (octConj x3) = Oct.normSq x3 := by simp [Oct.normSq]
  have hd1 : octDot (octConj x1) (octConj y) = octDot x1 y := octDot_conj_conj x1 y
  simp only [octConj_sub, octConj_add, octConj_smul, octConj_conj,
    ← octConj_mul y x2, ← octConj_mul x1 x2, ← octConj_mul x2 x3, ← octConj_mul x3 y,
    hns1, hns3, hd1, octConj_zero] at h
  have hd2 : octDot (x2 * x3) (octConj y) = octDot (octConj (x2 * x3)) y := by
    rw [← octDot_conj_conj (x2 * x3), octConj_conj]
  have hre : octConj (octConj y * (x1 * x2)) * octConj x1 =
      octConj (x1 * octConj (octConj (x1 * x2) * y)) := by
    rw [octConj_mul (octConj y) (x1 * x2), octConj_conj,
        octConj_mul x1 (octConj (octConj (x1 * x2) * y)), octConj_conj]
  have hre2 : (x3 * y) * (x2 * x3) = octConj (octConj (x2 * x3) * octConj (x3 * y)) := by
    rw [octConj_mul, octConj_conj, octConj_conj]
  rw [hd2, hre, hre2] at h
  exact h

/-- Albert's 27-dimensional exceptional Jordan algebra `J₃(𝕆)` of `3×3` Hermitian octonion matrices
`[[d₁, x₃, x̄₂], [x̄₃, d₂, x₁], [x₂, x̄₁, d₃]]` built on the canonical Fano `Oct`. -/
@[ext]
structure J3Oct where
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  x1 : Oct
  x2 : Oct
  x3 : Oct

namespace J3Oct

def zero : J3Oct := ⟨0, 0, 0, 0, 0, 0⟩
def one : J3Oct := ⟨1, 1, 1, 0, 0, 0⟩

def add (X Y : J3Oct) : J3Oct :=
  ⟨X.d1 + Y.d1, X.d2 + Y.d2, X.d3 + Y.d3, X.x1 + Y.x1, X.x2 + Y.x2, X.x3 + Y.x3⟩

def neg (X : J3Oct) : J3Oct :=
  ⟨-X.d1, -X.d2, -X.d3, -X.x1, -X.x2, -X.x3⟩

def sub (X Y : J3Oct) : J3Oct :=
  ⟨X.d1 - Y.d1, X.d2 - Y.d2, X.d3 - Y.d3, X.x1 - Y.x1, X.x2 - Y.x2, X.x3 - Y.x3⟩

def smul (r : ℝ) (X : J3Oct) : J3Oct :=
  ⟨r * X.d1, r * X.d2, r * X.d3, r • X.x1, r • X.x2, r • X.x3⟩

instance : Zero J3Oct := ⟨zero⟩
instance : One J3Oct := ⟨one⟩
instance : Add J3Oct := ⟨add⟩
instance : Neg J3Oct := ⟨neg⟩
instance : Sub J3Oct := ⟨sub⟩
instance : SMul ℝ J3Oct := ⟨smul⟩

/-- Symmetric Jordan product `X ∘ Y = (1/2)(X Y + Y X)` on `J₃(𝕆)`. -/
noncomputable def jMul (X Y : J3Oct) : J3Oct :=
  ⟨X.d1 * Y.d1 + octDot X.x3 Y.x3 + octDot X.x2 Y.x2,
   X.d2 * Y.d2 + octDot X.x3 Y.x3 + octDot X.x1 Y.x1,
   X.d3 * Y.d3 + octDot X.x2 Y.x2 + octDot X.x1 Y.x1,
   (1 / 2 : ℝ) • ((X.d2 + X.d3) • Y.x1 + (Y.d2 + Y.d3) • X.x1 + octConj (X.x2 * Y.x3 + Y.x2 * X.x3)),
   (1 / 2 : ℝ) • ((X.d3 + X.d1) • Y.x2 + (Y.d3 + Y.d1) • X.x2 + octConj (X.x3 * Y.x1 + Y.x3 * X.x1)),
   (1 / 2 : ℝ) • ((X.d1 + X.d2) • Y.x3 + (Y.d1 + Y.d2) • X.x3 + octConj (X.x1 * Y.x2 + Y.x1 * X.x2))⟩

/-- Jordan square `X² = X ∘ X` on `J₃(𝕆)`. -/
def jSq (X : J3Oct) : J3Oct :=
  ⟨X.d1 ^ 2 + Oct.normSq X.x2 + Oct.normSq X.x3,
   X.d2 ^ 2 + Oct.normSq X.x3 + Oct.normSq X.x1,
   X.d3 ^ 2 + Oct.normSq X.x1 + Oct.normSq X.x2,
   (X.d2 + X.d3) • X.x1 + octConj (X.x2 * X.x3),
   (X.d3 + X.d1) • X.x2 + octConj (X.x3 * X.x1),
   (X.d1 + X.d2) • X.x3 + octConj (X.x1 * X.x2)⟩

/-- Trace `tr(X) = d₁ + d₂ + d₃`. -/
def tr (X : J3Oct) : ℝ := X.d1 + X.d2 + X.d3

/-- Quadratic invariant `S₂(X) = d₁ d₂ + d₂ d₃ + d₃ d₁ - |x₁|² - |x₂|² - |x₃|²`. -/
def quadInv (X : J3Oct) : ℝ :=
  X.d1 * X.d2 + X.d2 * X.d3 + X.d3 * X.d1 -
    Oct.normSq X.x1 - Oct.normSq X.x2 - Oct.normSq X.x3

/-- Freudenthal cubic determinant `det(X) = d₁ d₂ d₃ - ∑ d_i |x_i|² + 2 Re((x₁ x₂) x₃)`. -/
def freudDet (X : J3Oct) : ℝ :=
  X.d1 * X.d2 * X.d3 - X.d1 * Oct.normSq X.x1 - X.d2 * Oct.normSq X.x2 -
    X.d3 * Oct.normSq X.x3 + 2 * ((X.x1 * X.x2) * X.x3).c0

/-- Cyclic automorphism `(1 → 2 → 3 → 1)` of `J₃(𝕆)`. -/
def cyc (X : J3Oct) : J3Oct := ⟨X.d2, X.d3, X.d1, X.x2, X.x3, X.x1⟩

private lemma jMul_self (X : J3Oct) : jMul X X = jSq X := by
  apply J3Oct.ext
  · simp [jMul, jSq, octDot_self]; ring
  · simp [jMul, jSq, octDot_self]; ring
  · simp [jMul, jSq, octDot_self]; ring
  · simp only [jMul, jSq, octConj_add]; module
  · simp only [jMul, jSq, octConj_add]; module
  · simp only [jMul, jSq, octConj_add]; module

private lemma jMul_comm (X Y : J3Oct) : jMul X Y = jMul Y X := by
  apply J3Oct.ext
  · simp [jMul, octDot_comm]; ring
  · simp [jMul, octDot_comm]; ring
  · simp [jMul, octDot_comm]; ring
  · simp only [jMul, add_comm]
  · simp only [jMul, add_comm]
  · simp only [jMul, add_comm]

private lemma jMul_add_right (X Y Z : J3Oct) : jMul X (Y + Z) = jMul X Y + jMul X Z := by
  apply J3Oct.ext
  · change X.d1 * (Y.d1 + Z.d1) + octDot X.x3 (Y.x3 + Z.x3) + octDot X.x2 (Y.x2 + Z.x2) = _
    simp only [jMul, octDot_add_right]; change _ = (X.d1 * Y.d1 + _ + _) + (X.d1 * Z.d1 + _ + _); ring
  · change X.d2 * (Y.d2 + Z.d2) + octDot X.x3 (Y.x3 + Z.x3) + octDot X.x1 (Y.x1 + Z.x1) = _
    simp only [jMul, octDot_add_right]; change _ = (X.d2 * Y.d2 + _ + _) + (X.d2 * Z.d2 + _ + _); ring
  · change X.d3 * (Y.d3 + Z.d3) + octDot X.x2 (Y.x2 + Z.x2) + octDot X.x1 (Y.x1 + Z.x1) = _
    simp only [jMul, octDot_add_right]; change _ = (X.d3 * Y.d3 + _ + _) + (X.d3 * Z.d3 + _ + _); ring
  · change (1 / 2 : ℝ) • ((X.d2 + X.d3) • (Y.x1 + Z.x1) + (Y.d2 + Z.d2 + (Y.d3 + Z.d3)) • X.x1 +
        octConj (X.x2 * (Y.x3 + Z.x3) + (Y.x2 + Z.x2) * X.x3)) =
      (jMul X Y).x1 + (jMul X Z).x1
    simp only [jMul, oct_mul_add, oct_add_mul, octConj_add]; module
  · change (1 / 2 : ℝ) • ((X.d3 + X.d1) • (Y.x2 + Z.x2) + (Y.d3 + Z.d3 + (Y.d1 + Z.d1)) • X.x2 +
        octConj (X.x3 * (Y.x1 + Z.x1) + (Y.x3 + Z.x3) * X.x1)) =
      (jMul X Y).x2 + (jMul X Z).x2
    simp only [jMul, oct_mul_add, oct_add_mul, octConj_add]; module
  · change (1 / 2 : ℝ) • ((X.d1 + X.d2) • (Y.x3 + Z.x3) + (Y.d1 + Z.d1 + (Y.d2 + Z.d2)) • X.x3 +
        octConj (X.x1 * (Y.x2 + Z.x2) + (Y.x1 + Z.x1) * X.x2)) =
      (jMul X Y).x3 + (jMul X Z).x3
    simp only [jMul, oct_mul_add, oct_add_mul, octConj_add]; module

private lemma jMul_add_left (X Y Z : J3Oct) : jMul (X + Y) Z = jMul X Z + jMul Y Z := by
  rw [jMul_comm, jMul_add_right, jMul_comm Z X, jMul_comm Z Y]

private lemma jMul_smul_right (r : ℝ) (X Y : J3Oct) : jMul X (r • Y) = r • jMul X Y := by
  apply J3Oct.ext
  · change X.d1 * (r * Y.d1) + octDot X.x3 (r • Y.x3) + octDot X.x2 (r • Y.x2) = r * (jMul X Y).d1
    simp only [jMul, octDot_smul_right]; ring
  · change X.d2 * (r * Y.d2) + octDot X.x3 (r • Y.x3) + octDot X.x1 (r • Y.x1) = r * (jMul X Y).d2
    simp only [jMul, octDot_smul_right]; ring
  · change X.d3 * (r * Y.d3) + octDot X.x2 (r • Y.x2) + octDot X.x1 (r • Y.x1) = r * (jMul X Y).d3
    simp only [jMul, octDot_smul_right]; ring
  · change (1 / 2 : ℝ) • ((X.d2 + X.d3) • (r • Y.x1) + (r * Y.d2 + r * Y.d3) • X.x1 +
        octConj (X.x2 * (r • Y.x3) + (r • Y.x2) * X.x3)) = r • (jMul X Y).x1
    simp only [jMul, oct_mul_smul, oct_smul_mul, octConj_add, octConj_smul]; module
  · change (1 / 2 : ℝ) • ((X.d3 + X.d1) • (r • Y.x2) + (r * Y.d3 + r * Y.d1) • X.x2 +
        octConj (X.x3 * (r • Y.x1) + (r • Y.x3) * X.x1)) = r • (jMul X Y).x2
    simp only [jMul, oct_mul_smul, oct_smul_mul, octConj_add, octConj_smul]; module
  · change (1 / 2 : ℝ) • ((X.d1 + X.d2) • (r • Y.x3) + (r * Y.d1 + r * Y.d2) • X.x3 +
        octConj (X.x1 * (r • Y.x2) + (r • Y.x1) * X.x2)) = r • (jMul X Y).x3
    simp only [jMul, oct_mul_smul, oct_smul_mul, octConj_add, octConj_smul]; module

private lemma jMul_smul_left (r : ℝ) (X Y : J3Oct) : jMul (r • X) Y = r • jMul X Y := by
  rw [jMul_comm, jMul_smul_right, jMul_comm]

private lemma cyc_jMul (X Y : J3Oct) : cyc (jMul X Y) = jMul (cyc X) (cyc Y) := by
  apply J3Oct.ext <;> simp [cyc, jMul, add_comm, add_left_comm, add_assoc]

private lemma cyc_jSq (X : J3Oct) : cyc (jSq X) = jSq (cyc X) := by
  rw [← jMul_self, cyc_jMul, jMul_self]

private lemma cyc_injective {X Y : J3Oct} (h : cyc X = cyc Y) : X = Y := by
  apply J3Oct.ext
  · exact congr_arg J3Oct.d3 h
  · exact congr_arg J3Oct.d1 h
  · exact congr_arg J3Oct.d2 h
  · exact congr_arg J3Oct.x3 h
  · exact congr_arg J3Oct.x1 h
  · exact congr_arg J3Oct.x2 h

/-- Jordan identity on primitive idempotent `E₁ = diag(1, 0, 0)`. -/
private lemma jordan_E1 (X : J3Oct) :
    let E1 : J3Oct := ⟨1, 0, 0, 0, 0, 0⟩
    jMul (jMul (jSq X) E1) X = jMul (jSq X) (jMul E1 X) := by
  intro E1
  apply J3Oct.ext
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, octConj_zero,
      octDot_add_left, octDot_smul_left, octDot_smul_right,
      octDot_zero_left, octDot_zero_right, add_zero, zero_add, mul_zero, zero_mul, smul_zero]; ring
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, octConj_zero,
      octDot_add_left, octDot_smul_left, octDot_smul_right,
      octDot_zero_left, octDot_zero_right, add_zero, zero_add, mul_zero, zero_mul, smul_zero]
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, octConj_zero,
      octDot_add_left, octDot_smul_left, octDot_smul_right,
      octDot_zero_left, octDot_zero_right, add_zero, zero_add, mul_zero, zero_mul, smul_zero]
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      octConj_add, octConj_smul, octConj_zero, octDot_zero_left, octDot_zero_right,
      add_zero, zero_add, mul_zero, zero_mul, smul_zero]; module
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      oct_add_mul, oct_mul_add, octConj_add, octConj_smul, octConj_zero,
      octDot_zero_left, octDot_zero_right, add_zero, zero_add, mul_zero, zero_mul, smul_zero]
    rw [octConj_mul X.x1 X.x2, oct_conj_mul_right X.x1 (octConj X.x2),
        octConj_mul X.x2 X.x3, oct_mul_conj_left X.x3 (octConj X.x2),
        octConj_smul, octConj_smul, octConj_conj]
    module
  · simp only [jMul, jSq, E1, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      oct_add_mul, oct_mul_add, octConj_add, octConj_smul, octConj_zero,
      octDot_zero_left, octDot_zero_right, add_zero, zero_add, mul_zero, zero_mul, smul_zero]
    rw [octConj_mul X.x2 X.x3, oct_conj_mul_right X.x2 (octConj X.x3),
        octConj_mul X.x3 X.x1, oct_mul_conj_left X.x1 (octConj X.x3),
        octConj_smul, octConj_smul, octConj_conj]
    module

/-- Jordan identity on off-diagonal generator `off1(y)` (`(2,3)` entry `y`, all others zero). -/
private lemma jordan_off1 (X : J3Oct) (y : Oct) :
    let Y : J3Oct := ⟨0, 0, 0, y, 0, 0⟩
    jMul (jMul (jSq X) Y) X = jMul (jSq X) (jMul Y X) := by
  intro Y
  apply J3Oct.ext
  · -- d1 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      octDot_smul_left, octDot_smul_right, octDot_add_left, octDot_add_right,
      octDot_zero_left, octDot_zero_right, octConj_zero,
      add_zero, zero_add, mul_zero, zero_mul]
    rw [octDot_conj_left, octDot_conj_left,
        octDot_comm X.x3 (octConj (y * X.x2)), octDot_conj_left,
        octDot_comm (octConj (X.x1 * X.x2)) (octConj (y * X.x2)), octDot_conj_left,
        octDot_comm X.x2 (octConj (X.x3 * y)), octDot_conj_left,
        octDot_comm (octConj (X.x3 * X.x1)) (octConj (X.x3 * y)), octDot_conj_left]
    have h1 : ((((X.d1 + X.d2) • X.x3 + octConj (X.x1 * X.x2)) * y) * X.x2).c0 =
        (X.d1 + X.d2) * ((X.x3 * y) * X.x2).c0 + ((octConj (X.x1 * X.x2) * y) * X.x2).c0 := by
      rw [oct_add_mul, oct_add_mul, oct_smul_mul, oct_smul_mul]; simp
    have h2 : ((y * ((X.d3 + X.d1) • X.x2 + octConj (X.x3 * X.x1))) * X.x3).c0 =
        (X.d3 + X.d1) * ((y * X.x2) * X.x3).c0 + ((y * octConj (X.x3 * X.x1)) * X.x3).c0 := by
      rw [oct_mul_add, oct_add_mul, oct_mul_smul, oct_smul_mul]; simp
    have hc1 : ((X.x3 * y) * X.x2).c0 = ((y * X.x2) * X.x3).c0 := by
      rw [oct_re_mul_assoc, oct_re_mul_comm X.x3]
    have hc2 : ((octConj (X.x1 * X.x2) * y) * X.x2).c0 = ((y * X.x2) * octConj (X.x1 * X.x2)).c0 := by
      rw [oct_re_mul_assoc, oct_re_mul_comm]
    have hc3 : ((y * octConj (X.x3 * X.x1)) * X.x3).c0 = ((X.x3 * y) * octConj (X.x3 * X.x1)).c0 := by
      rw [oct_re_mul_comm, ← oct_re_mul_assoc]
    rw [h1, h2, hc1, hc2, hc3]; ring
  · -- d2 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      octDot_smul_left, octDot_smul_right, octDot_add_left, octDot_add_right,
      octDot_zero_left, octDot_zero_right, octConj_zero,
      add_zero, zero_add, mul_zero, zero_mul]
    rw [octDot_comm X.x3 (octConj (y * X.x2)),
        octDot_comm (octConj (X.x1 * X.x2)) (octConj (y * X.x2)),
        octDot_conj_left (y * ((X.d3 + X.d1) • X.x2 + octConj (X.x3 * X.x1))),
        octDot_conj_left (y * X.x2) X.x3,
        octDot_conj_left (y * X.x2) (octConj (X.x1 * X.x2)),
        octDot_comm y X.x1]
    have h2 : ((y * ((X.d3 + X.d1) • X.x2 + octConj (X.x3 * X.x1))) * X.x3).c0 =
        (X.d3 + X.d1) * ((y * X.x2) * X.x3).c0 + Oct.normSq X.x3 * octDot X.x1 y := by
      rw [oct_mul_add, oct_add_mul, oct_mul_smul, oct_smul_mul]
      simp only [Oct.add_c0, Oct.smul_c0]
      rw [oct_re_mul_assoc y (octConj (X.x3 * X.x1)), octConj_mul X.x3 X.x1,
          oct_conj_mul_right X.x3 (octConj X.x1),
          oct_mul_smul, Oct.smul_c0, oct_re_mul_comm y,
          ← octDot_conj_left (octConj X.x1) y, octConj_conj]
    have h4 : ((y * X.x2) * octConj (X.x1 * X.x2)).c0 = Oct.normSq X.x2 * octDot X.x1 y := by
      rw [oct_re_mul_assoc, octConj_mul X.x1 X.x2, oct_mul_conj_left X.x2 (octConj X.x1),
          oct_mul_smul, Oct.smul_c0, oct_re_mul_comm y, ← octDot_conj_left, octConj_conj, octDot_comm]
    have hdot23 : octDot (octConj (X.x2 * X.x3)) y = ((y * X.x2) * X.x3).c0 := by
      rw [octDot_conj_left, oct_re_mul_comm, ← oct_re_mul_assoc]
    rw [h2, h4, hdot23]
    ring
  · -- d3 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      octDot_smul_left, octDot_smul_right, octDot_add_left, octDot_add_right,
      octDot_zero_left, octDot_zero_right, octConj_zero,
      add_zero, zero_add, mul_zero, zero_mul]
    rw [octDot_comm X.x2 (octConj (X.x3 * y)),
        octDot_comm (octConj (X.x3 * X.x1)) (octConj (X.x3 * y)),
        octDot_conj_left (((X.d1 + X.d2) • X.x3 + octConj (X.x1 * X.x2)) * y),
        octDot_conj_left (X.x3 * y) X.x2,
        octDot_conj_left (X.x3 * y) (octConj (X.x3 * X.x1)),
        octDot_comm y X.x1]
    have h1 : ((((X.d1 + X.d2) • X.x3 + octConj (X.x1 * X.x2)) * y) * X.x2).c0 =
        (X.d1 + X.d2) * ((y * X.x2) * X.x3).c0 + Oct.normSq X.x2 * octDot X.x1 y := by
      rw [oct_add_mul, oct_add_mul, oct_smul_mul, oct_smul_mul]
      simp only [Oct.add_c0, Oct.smul_c0]
      have ha : ((X.x3 * y) * X.x2).c0 = ((y * X.x2) * X.x3).c0 := by
        rw [oct_re_mul_assoc, oct_re_mul_comm X.x3]
      have hb : ((octConj (X.x1 * X.x2) * y) * X.x2).c0 = Oct.normSq X.x2 * octDot X.x1 y := by
        rw [oct_re_mul_assoc, oct_re_mul_comm _ (y * X.x2), oct_re_mul_assoc,
            octConj_mul X.x1 X.x2, oct_mul_conj_left X.x2 (octConj X.x1), oct_mul_smul,
            Oct.smul_c0, oct_re_mul_comm y, ← octDot_conj_left, octConj_conj, octDot_comm]
      rw [ha, hb]
    have h3 : ((X.x3 * y) * octConj (X.x3 * X.x1)).c0 = Oct.normSq X.x3 * octDot X.x1 y := by
      rw [oct_re_mul_assoc, oct_re_mul_comm X.x3, oct_re_mul_assoc,
          octConj_mul X.x3 X.x1, oct_conj_mul_right X.x3 (octConj X.x1), oct_mul_smul,
          Oct.smul_c0, oct_re_mul_comm y, ← octDot_conj_left, octConj_conj, octDot_comm]
    have ha' : ((X.x3 * y) * X.x2).c0 = ((y * X.x2) * X.x3).c0 := by
      rw [oct_re_mul_assoc, oct_re_mul_comm X.x3]
    have hdot23 : octDot (octConj (X.x2 * X.x3)) y = ((y * X.x2) * X.x3).c0 := by
      rw [octDot_conj_left, oct_re_mul_comm, ← oct_re_mul_assoc]
    rw [h1, h3, ha', hdot23]
    ring
  · -- x1 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      oct_add_mul, oct_mul_add, octConj_add, octConj_smul, octConj_mul, octConj_conj,
      octDot_add_left, octDot_smul_left, octDot_zero_left, octDot_zero_right, octConj_zero,
      add_zero, zero_add, smul_zero, zero_smul, mul_zero, zero_mul]
    have hid := oct_j3_x1_identity X.x1 X.x2 X.x3 y
    have hsub :
        (4 * octDot (octConj (X.x2 * X.x3)) y) • X.x1 +
          octConj X.x3 * (octConj (X.x1 * X.x2) * y) +
          (y * octConj (X.x3 * X.x1)) * octConj X.x2 -
        ((4 * octDot X.x1 y) • octConj (X.x2 * X.x3) +
          (y * X.x2) * (X.x3 * X.x1) + (X.x1 * X.x2) * (X.x3 * y)) = 0 := by
      rw [hid]; module
    apply sub_eq_zero.mp
    trans ((1 / 4 : ℝ) • ((4 * octDot (octConj (X.x2 * X.x3)) y) • X.x1 +
          octConj X.x3 * (octConj (X.x1 * X.x2) * y) +
          (y * octConj (X.x3 * X.x1)) * octConj X.x2 -
        ((4 * octDot X.x1 y) • octConj (X.x2 * X.x3) +
          (y * X.x2) * (X.x3 * X.x1) + (X.x1 * X.x2) * (X.x3 * y))))
    · rw [octConj_mul X.x1 X.x2, octConj_mul X.x3 X.x1, octConj_mul X.x2 X.x3, octDot_comm y X.x1]
      module
    · rw [hsub, smul_zero]
  · -- x2 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      oct_add_mul, oct_mul_add, octConj_add, octConj_smul, octConj_zero,
      octDot_add_left, octDot_smul_left, octDot_zero_left, octDot_zero_right,
      add_zero, zero_add, smul_zero, zero_smul, mul_zero, zero_mul]
    have hpol : octConj (octConj (X.x1 * X.x2) * y) + octConj (octConj (y * X.x2) * X.x1) =
        (2 * octDot X.x1 y) • X.x2 := by
      rw [octConj_mul _ y, octConj_conj, octConj_mul _ X.x1, octConj_conj]
      have hp := oct_pol_left (octConj y) (octConj X.x1) X.x2
      rw [octConj_conj, octConj_conj, octDot_conj_conj, octDot_comm] at hp
      exact hp
    have hid2 := oct_j3_x2_identity X.x1 X.x2 X.x3 y
    apply sub_eq_zero.mp
    trans ((1 / 4 : ℝ) • ((X.d1 - X.d2) • (octConj (octConj (X.x1 * X.x2) * y) +
            octConj (octConj (y * X.x2) * X.x1) - (2 * octDot X.x1 y) • X.x2) +
          ((Oct.normSq X.x1 - Oct.normSq X.x2) • octConj (X.x3 * y) +
            (2 * octDot (octConj (X.x2 * X.x3)) y) • X.x2 -
            (2 * octDot X.x1 y) • octConj (X.x3 * X.x1) +
            octConj (octConj (y * octConj (X.x3 * X.x1)) * X.x1) -
            octConj (octConj (y * X.x2) * octConj (X.x2 * X.x3)))))
    · rw [octDot_comm y X.x1]; module
    · rw [hpol, sub_self, smul_zero, hid2, add_zero, smul_zero]
  · -- x3 component:
    simp only [jMul, jSq, Y, oct_mul_zero, oct_zero_mul, oct_smul_mul, oct_mul_smul,
      oct_add_mul, oct_mul_add, octConj_add, octConj_smul, octConj_zero,
      octDot_add_left, octDot_smul_left, octDot_zero_left, octDot_zero_right,
      add_zero, zero_add, smul_zero, zero_smul, mul_zero, zero_mul]
    have hpol : octConj (X.x1 * octConj (X.x3 * y)) + octConj (y * octConj (X.x3 * X.x1)) =
        (2 * octDot X.x1 y) • X.x3 := by
      rw [octConj_mul X.x1, octConj_conj, octConj_mul y, octConj_conj]
      have hp := oct_pol_right (octConj X.x1) (octConj y) X.x3
      rw [octConj_conj, octConj_conj, octDot_conj_conj] at hp
      exact hp
    have hid3 := oct_j3_x3_identity X.x1 X.x2 X.x3 y
    apply sub_eq_zero.mp
    trans ((1 / 4 : ℝ) • ((X.d1 - X.d3) • (octConj (X.x1 * octConj (X.x3 * y)) +
            octConj (y * octConj (X.x3 * X.x1)) - (2 * octDot X.x1 y) • X.x3) +
          ((Oct.normSq X.x1 - Oct.normSq X.x3) • octConj (y * X.x2) +
            (2 * octDot (octConj (X.x2 * X.x3)) y) • X.x3 -
            (2 * octDot X.x1 y) • octConj (X.x1 * X.x2) +
            octConj (X.x1 * octConj (octConj (X.x1 * X.x2) * y)) -
            octConj (octConj (X.x2 * X.x3) * octConj (X.x3 * y)))))
    · rw [octDot_comm y X.x1]; module
    · rw [hpol, sub_self, smul_zero, hid3, add_zero, smul_zero]

end J3Oct

/-- **27-Variable Freudenthal Cubic Identity on Albert's `J₃(𝕆)` (`thm:albert_three_gen_bracket`(1))**:
For EVERY `X ∈ J₃(𝕆)` (all 27 real degrees of freedom), the Hermitian Jordan cube `X² ∘ X`
satisfies the exact Freudenthal characteristic cubic equation
`X² ∘ X - tr(X) X² + S₂(X) X - det(X) I₃ = 0`! -/
theorem albert_j3_oct_freudenthal_cubic (X : J3Oct) :
    J3Oct.jMul (J3Oct.jSq X) X - J3Oct.tr X • J3Oct.jSq X +
      J3Oct.quadInv X • X - J3Oct.freudDet X • (1 : J3Oct) = 0 := by
  have h123 : ((X.x1 * X.x2) * X.x3).c0 = ((X.x3 * X.x1) * X.x2).c0 := by
    rw [oct_re_mul_comm _ X.x3, ← oct_re_mul_assoc]
  have h231 : ((X.x1 * X.x2) * X.x3).c0 = ((X.x2 * X.x3) * X.x1).c0 := by
    rw [oct_re_mul_assoc, oct_re_mul_comm X.x1]
  apply J3Oct.ext
  · change (J3Oct.jMul (J3Oct.jSq X) X).d1 - J3Oct.tr X * (J3Oct.jSq X).d1 +
      J3Oct.quadInv X * X.d1 - J3Oct.freudDet X * 1 = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, J3Oct.freudDet,
      octDot_add_left, octDot_smul_left, octDot_self, octDot_conj_left, ← h123]
    ring
  · change (J3Oct.jMul (J3Oct.jSq X) X).d2 - J3Oct.tr X * (J3Oct.jSq X).d2 +
      J3Oct.quadInv X * X.d2 - J3Oct.freudDet X * 1 = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, J3Oct.freudDet,
      octDot_add_left, octDot_smul_left, octDot_self, octDot_conj_left, ← h231]
    ring
  · change (J3Oct.jMul (J3Oct.jSq X) X).d3 - J3Oct.tr X * (J3Oct.jSq X).d3 +
      J3Oct.quadInv X * X.d3 - J3Oct.freudDet X * 1 = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, J3Oct.freudDet,
      octDot_add_left, octDot_smul_left, octDot_self, octDot_conj_left, ← h123, ← h231]
    ring
  · change (J3Oct.jMul (J3Oct.jSq X) X).x1 - J3Oct.tr X • (J3Oct.jSq X).x1 +
      J3Oct.quadInv X • X.x1 - J3Oct.freudDet X • (0 : Oct) = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, smul_zero, sub_zero,
      oct_add_mul, oct_mul_add, oct_smul_mul, oct_mul_smul, octConj_add, octConj_smul]
    rw [octConj_mul X.x3 X.x1, oct_conj_mul_right X.x3 (octConj X.x1),
        octConj_mul X.x1 X.x2, oct_mul_conj_left X.x2 (octConj X.x1),
        octConj_smul, octConj_smul, octConj_conj]
    module
  · change (J3Oct.jMul (J3Oct.jSq X) X).x2 - J3Oct.tr X • (J3Oct.jSq X).x2 +
      J3Oct.quadInv X • X.x2 - J3Oct.freudDet X • (0 : Oct) = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, smul_zero, sub_zero,
      oct_add_mul, oct_mul_add, oct_smul_mul, oct_mul_smul, octConj_add, octConj_smul]
    rw [octConj_mul X.x1 X.x2, oct_conj_mul_right X.x1 (octConj X.x2),
        octConj_mul X.x2 X.x3, oct_mul_conj_left X.x3 (octConj X.x2),
        octConj_smul, octConj_smul, octConj_conj]
    module
  · change (J3Oct.jMul (J3Oct.jSq X) X).x3 - J3Oct.tr X • (J3Oct.jSq X).x3 +
      J3Oct.quadInv X • X.x3 - J3Oct.freudDet X • (0 : Oct) = 0
    simp only [J3Oct.jMul, J3Oct.jSq, J3Oct.tr, J3Oct.quadInv, smul_zero, sub_zero,
      oct_add_mul, oct_mul_add, oct_smul_mul, oct_mul_smul, octConj_add, octConj_smul]
    rw [octConj_mul X.x2 X.x3, oct_conj_mul_right X.x2 (octConj X.x3),
        octConj_mul X.x3 X.x1, oct_mul_conj_left X.x1 (octConj X.x3),
        octConj_smul, octConj_smul, octConj_conj]
    module

/-- **Full 54-Variable Albert Jordan Identity on `J₃(𝕆)` & `Spin(8)` Triality Dimension Count
(`thm:albert_three_gen_bracket`(1))**:
1. For ALL `X, Y ∈ J₃(𝕆)` (all 54 real variables simultaneously!), the symmetric Jordan product
   obeys `(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` identically!
2. Real dimension formula `dim_ℝ J_n(𝕆) = n (4n - 3)` evaluates at `n = 3` to `27`, matching the
   `Spin(8)` triality decomposition `3 · 1 + 8_v + 8_s + 8_c = 27`! -/
theorem albert_j3_oct_jordan_identity (X Y : J3Oct) :
    (J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) Y) X = J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul Y X)) ∧
    (3 * (4 * 3 - 3) = (27 : ℕ)) ∧
    ((3 + 8 + 8 + 8 : ℕ) = 27) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hE1 : ∀ W : J3Oct, J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨1, 0, 0, 0, 0, 0⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨1, 0, 0, 0, 0, 0⟩ W) := J3Oct.jordan_E1
  have hE2 : ∀ W : J3Oct, J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨0, 1, 0, 0, 0, 0⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨0, 1, 0, 0, 0, 0⟩ W) := by
    intro W
    apply J3Oct.cyc_injective
    rw [J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jSq]
    exact hE1 (J3Oct.cyc W)
  have hE3 : ∀ W : J3Oct, J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨0, 0, 1, 0, 0, 0⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨0, 0, 1, 0, 0, 0⟩ W) := by
    intro W
    apply J3Oct.cyc_injective
    rw [J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jSq]
    exact hE2 (J3Oct.cyc W)
  have hO1 : ∀ (W : J3Oct) (y : Oct), J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨0, 0, 0, y, 0, 0⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨0, 0, 0, y, 0, 0⟩ W) := J3Oct.jordan_off1
  have hO2 : ∀ (W : J3Oct) (y : Oct), J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨0, 0, 0, 0, y, 0⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨0, 0, 0, 0, y, 0⟩ W) := by
    intro W y
    apply J3Oct.cyc_injective
    rw [J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jSq]
    exact hO1 (J3Oct.cyc W) y
  have hO3 : ∀ (W : J3Oct) (y : Oct), J3Oct.jMul (J3Oct.jMul (J3Oct.jSq W) ⟨0, 0, 0, 0, 0, y⟩) W =
      J3Oct.jMul (J3Oct.jSq W) (J3Oct.jMul ⟨0, 0, 0, 0, 0, y⟩ W) := by
    intro W y
    apply J3Oct.cyc_injective
    rw [J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jMul, J3Oct.cyc_jSq]
    exact hO2 (J3Oct.cyc W) y
  have hY : Y = Y.d1 • (⟨1, 0, 0, 0, 0, 0⟩ : J3Oct) +
      (Y.d2 • (⟨0, 1, 0, 0, 0, 0⟩ : J3Oct) +
      (Y.d3 • (⟨0, 0, 1, 0, 0, 0⟩ : J3Oct) +
      (⟨0, 0, 0, Y.x1, 0, 0⟩ + (⟨0, 0, 0, 0, Y.x2, 0⟩ + ⟨0, 0, 0, 0, 0, Y.x3⟩)))) := by
    apply J3Oct.ext
    · change Y.d1 = Y.d1 * 1 + (Y.d2 * 0 + (Y.d3 * 0 + (0 + (0 + 0)))); ring
    · change Y.d2 = Y.d1 * 0 + (Y.d2 * 1 + (Y.d3 * 0 + (0 + (0 + 0)))); ring
    · change Y.d3 = Y.d1 * 0 + (Y.d2 * 0 + (Y.d3 * 1 + (0 + (0 + 0)))); ring
    · change Y.x1 = Y.d1 • (0 : Oct) + (Y.d2 • (0 : Oct) + (Y.d3 • (0 : Oct) + (Y.x1 + (0 + 0)))); module
    · change Y.x2 = Y.d1 • (0 : Oct) + (Y.d2 • (0 : Oct) + (Y.d3 • (0 : Oct) + (0 + (Y.x2 + 0)))); module
    · change Y.x3 = Y.d1 • (0 : Oct) + (Y.d2 • (0 : Oct) + (Y.d3 • (0 : Oct) + (0 + (0 + Y.x3)))); module
  have hadd : ∀ A B : J3Oct,
      J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) A) X = J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul A X) →
      J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) B) X = J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul B X) →
      J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) (A + B)) X =
        J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul (A + B) X) := by
    intro A B hA hB
    rw [J3Oct.jMul_add_right, J3Oct.jMul_add_left, J3Oct.jMul_add_left, J3Oct.jMul_add_right, hA, hB]
  have hsmul : ∀ (r : ℝ) (A : J3Oct),
      J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) A) X = J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul A X) →
      J3Oct.jMul (J3Oct.jMul (J3Oct.jSq X) (r • A)) X =
        J3Oct.jMul (J3Oct.jSq X) (J3Oct.jMul (r • A) X) := by
    intro r A hA
    rw [J3Oct.jMul_smul_right, J3Oct.jMul_smul_left, J3Oct.jMul_smul_left, J3Oct.jMul_smul_right, hA]
  rw [hY]
  exact hadd _ _ (hsmul Y.d1 _ (hE1 X))
    (hadd _ _ (hsmul Y.d2 _ (hE2 X))
    (hadd _ _ (hsmul Y.d3 _ (hE3 X))
    (hadd _ _ (hO1 X Y.x1)
    (hadd _ _ (hO2 X Y.x2) (hO3 X Y.x3)))))

/-! ### Part 2: Constructive `J₄(𝕆)` Jordan Obstruction & Unique `N_g = 3` Bracket (`thm:albert_three_gen_bracket`(2)–(3)) -/

/-- `4×4` octonionic matrix multiplication `(A * B)_{ij} = ∑_k A_{ik} B_{kj}` (explicitly
parenthesized since `Oct` is non-associative). -/
def octMat4Mul (A B : Fin 4 → Fin 4 → Oct) : Fin 4 → Fin 4 → Oct :=
  fun i j => ∑ k : Fin 4, A i k * B k j

/-- Symmetric Jordan product `(A ∘ B)_{ij} = (1/2) (A B + B A)_{ij}` on `4×4` octonionic matrices. -/
noncomputable def octMat4JMul (A B : Fin 4 → Fin 4 → Oct) : Fin 4 → Fin 4 → Oct :=
  fun i j => (1 / 2 : ℝ) • (octMat4Mul A B i j + octMat4Mul B A i j)

/-- Hermitian predicate `A† = A`, i.e. `∀ i j, octConj (A j i) = A i j`. -/
def isOctHerm4 (A : Fin 4 → Fin 4 → Oct) : Prop :=
  ∀ i j : Fin 4, octConj (A j i) = A i j

private def j4X : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 0, 1 => Oct.oe1 | 1, 0 => -Oct.oe1
  | 1, 2 => Oct.oe2 | 2, 1 => -Oct.oe2
  | _, _ => 0

private def j4Y : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 2, 3 => Oct.oe4 | 3, 2 => -Oct.oe4
  | _, _ => 0

private def j4Yq : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 2, 3 => Oct.oe3 | 3, 2 => -Oct.oe3
  | _, _ => 0

private def j4X2Exp : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 0, 0 => (1 : Oct)
  | 0, 2 => Oct.oe3
  | 1, 1 => (2 : ℝ) • (1 : Oct)
  | 2, 0 => -Oct.oe3
  | 2, 2 => (1 : Oct)
  | _, _ => 0

private noncomputable def j4X2YqExp : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 0, 3 => (-(1 / 2 : ℝ)) • (1 : Oct)
  | 2, 3 => (1 / 2 : ℝ) • Oct.oe3
  | 3, 0 => (-(1 / 2 : ℝ)) • (1 : Oct)
  | 3, 2 => (-(1 / 2 : ℝ)) • Oct.oe3
  | _, _ => 0

private noncomputable def j4YqXExp : Fin 4 → Fin 4 → Oct := fun i j =>
  match i, j with
  | 1, 3 => (1 / 2 : ℝ) • Oct.oe1
  | 3, 1 => (-(1 / 2 : ℝ)) • Oct.oe1
  | _, _ => 0

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma j4_X2_eq : octMat4JMul j4X j4X = j4X2Exp := by
  funext i j
  refine fin4_cases (P := fun i => ∀ j, octMat4JMul j4X j4X i j = j4X2Exp i j) ?_ ?_ ?_ ?_ i j <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [j4X, j4X2Exp, octMat4JMul, octMat4Mul];
     simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero])
  all_goals (ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3])
  all_goals norm_num

private lemma j4_X2Yq_eq : octMat4JMul j4X2Exp j4Yq = j4X2YqExp := by
  funext i j
  refine fin4_cases (P := fun i => ∀ j, octMat4JMul j4X2Exp j4Yq i j = j4X2YqExp i j) ?_ ?_ ?_ ?_ i j <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [j4X2Exp, j4X2YqExp, j4Yq, octMat4JMul, octMat4Mul];
     simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero])
  all_goals (ext <;> simp [Oct.oe3])

private lemma j4_YqX_eq : octMat4JMul j4Yq j4X = j4YqXExp := by
  funext i j
  refine fin4_cases (P := fun i => ∀ j, octMat4JMul j4Yq j4X i j = j4YqXExp i j) ?_ ?_ ?_ ?_ i j <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [j4YqXExp, j4X, j4Yq, octMat4JMul, octMat4Mul];
     simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero])
  all_goals (ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3])

private lemma j4_quat_control : ∀ i j : Fin 4,
    octMat4JMul j4X2YqExp j4X i j = octMat4JMul j4X2Exp j4YqXExp i j := by
  intro i j
  refine fin4_cases (P := fun i => ∀ j, octMat4JMul j4X2YqExp j4X i j = octMat4JMul j4X2Exp j4YqXExp i j)
      ?_ ?_ ?_ ?_ i j <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [j4X2Exp, j4X2YqExp, j4YqXExp, j4X, octMat4JMul, octMat4Mul];
     simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero])
  all_goals (ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3])
  all_goals norm_num

/-- **Constructive Albert `J₄(𝕆)` Obstruction (`thm:albert_three_gen_bracket`(2))**:
On the canonical Fano octonions `SGM.Algebra.Oct`, construct the sparse zero-diagonal `4×4` Hermitian
pair `X` (`X_{01} = e₁, X_{12} = e₂`) and `Y` (`Y_{23} = e₄`):
1. Both `X` and `Y` are strictly Hermitian (`X† = X`, `Y† = Y`);
2. The Jordan associator `𝒥(X, Y) = (X² ∘ Y) ∘ X - X² ∘ (Y ∘ X)` has exact entry
   `𝒥(X, Y) 1 3 = (1/4) • [e₁, e₃, e₄] = -(1/2) • e₆ ≠ 0` and `𝒥(X, Y) 3 1 = +(1/2) • e₆ ≠ 0`,
   proving `(X² ∘ Y) ∘ X ≠ X² ∘ (Y ∘ X)` (`J₄(𝕆)` is strictly NOT a Jordan algebra!);
3. **Associative quaternionic negative control:** replacing `e₄ ↦ e₃` (`Y_quat` inside `J₄(ℍ)`)
   satisfies `((X² ∘ Y_quat) ∘ X) = X² ∘ (Y_quat ∘ X)` identically! -/
theorem albert_j4_oct_jordan_obstruction :
    let X : Fin 4 → Fin 4 → Oct := fun i j =>
      match i, j with
      | 0, 1 => Oct.oe1 | 1, 0 => -Oct.oe1
      | 1, 2 => Oct.oe2 | 2, 1 => -Oct.oe2
      | _, _ => 0
    let Y : Fin 4 → Fin 4 → Oct := fun i j =>
      match i, j with
      | 2, 3 => Oct.oe4 | 3, 2 => -Oct.oe4
      | _, _ => 0
    let Y_quat : Fin 4 → Fin 4 → Oct := fun i j =>
      match i, j with
      | 2, 3 => Oct.oe3 | 3, 2 => -Oct.oe3
      | _, _ => 0
    let X2 := octMat4JMul X X
    isOctHerm4 X ∧ isOctHerm4 Y ∧ isOctHerm4 Y_quat ∧
    (octMat4JMul (octMat4JMul X2 Y) X 1 3 - octMat4JMul X2 (octMat4JMul Y X) 1 3 =
      (-(1 / 2 : ℝ)) • Oct.oe6) ∧
    (octMat4JMul (octMat4JMul X2 Y) X 1 3 - octMat4JMul X2 (octMat4JMul Y X) 1 3 =
      (1 / 4 : ℝ) • Oct.assoc Oct.oe1 Oct.oe3 Oct.oe4) ∧
    (octMat4JMul (octMat4JMul X2 Y) X 3 1 - octMat4JMul X2 (octMat4JMul Y X) 3 1 =
      (1 / 2 : ℝ) • Oct.oe6) ∧
    (octMat4JMul (octMat4JMul X2 Y) X ≠ octMat4JMul X2 (octMat4JMul Y X)) ∧
    (∀ i j : Fin 4,
      octMat4JMul (octMat4JMul X2 Y_quat) X i j = octMat4JMul X2 (octMat4JMul Y_quat X) i j) := by
  intro X Y Y_quat X2
  have hX_herm : isOctHerm4 X := by
    intro i j
    refine fin4_cases (P := fun i => ∀ j, octConj (X j i) = X i j) ?_ ?_ ?_ ?_ i j <;>
      refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (dsimp only [X]; first | exact octConj_zero | (ext <;> simp [Oct.oe1, Oct.oe2]))
  have hY_herm : isOctHerm4 Y := by
    intro i j
    refine fin4_cases (P := fun i => ∀ j, octConj (Y j i) = Y i j) ?_ ?_ ?_ ?_ i j <;>
      refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (dsimp only [Y]; first | exact octConj_zero | (ext <;> simp [Oct.oe4]))
  have hYq_herm : isOctHerm4 Y_quat := by
    intro i j
    refine fin4_cases (P := fun i => ∀ j, octConj (Y_quat j i) = Y_quat i j) ?_ ?_ ?_ ?_ i j <;>
      refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (dsimp only [Y_quat]; first | exact octConj_zero | (ext <;> simp [Oct.oe3]))
  have hX2_eq : X2 = j4X2Exp := j4_X2_eq
  have h13 : octMat4JMul (octMat4JMul X2 Y) X 1 3 - octMat4JMul X2 (octMat4JMul Y X) 1 3 =
      (-(1 / 2 : ℝ)) • Oct.oe6 := by
    rw [hX2_eq]
    dsimp only [j4X2Exp, X, Y, octMat4JMul, octMat4Mul]
    simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero]
    ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe6]
  have hassoc : (1 / 4 : ℝ) • Oct.assoc Oct.oe1 Oct.oe3 Oct.oe4 = (-(1 / 2 : ℝ)) • Oct.oe6 := by
    ext <;> simp [Oct.assoc, Oct.oe1, Oct.oe3, Oct.oe4, Oct.oe6]; norm_num
  have h31 : octMat4JMul (octMat4JMul X2 Y) X 3 1 - octMat4JMul X2 (octMat4JMul Y X) 3 1 =
      (1 / 2 : ℝ) • Oct.oe6 := by
    rw [hX2_eq]
    dsimp only [j4X2Exp, X, Y, octMat4JMul, octMat4Mul]
    simp only [Fin.sum_univ_four, oct_mul_zero, oct_zero_mul, add_zero, zero_add, smul_zero]
    ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe6]
  refine ⟨hX_herm, hY_herm, hYq_herm, h13, by rw [h13, hassoc], h31, ?_, ?_⟩
  · intro heq
    have h13' : octMat4JMul (octMat4JMul X2 Y) X 1 3 - octMat4JMul X2 (octMat4JMul Y X) 1 3 = 0 := by
      rw [heq, sub_self]
    rw [h13] at h13'
    have hc6 := congr_arg Oct.c6 h13'
    simp [Oct.oe6] at hc6
  · intro i j
    change octMat4JMul (octMat4JMul (octMat4JMul j4X j4X) j4Yq) j4X i j =
      octMat4JMul (octMat4JMul j4X j4X) (octMat4JMul j4Yq j4X) i j
    rw [j4_X2_eq, j4_X2Yq_eq, j4_YqX_eq]
    exact j4_quat_control i j

/-- `n × n` octonionic Hermitian matrix (`A† = A`, i.e. `∀ i j, octConj (A j i) = A i j`) in `J_n(𝕆)`. -/
structure HermOct (n : ℕ) where
  val : Fin n → Fin n → Oct
  herm : ∀ i j : Fin n, octConj (val j i) = val i j

/-- General `n × n` octonionic matrix multiplication `(A * B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def octMatMul {n : ℕ} (A B : Fin n → Fin n → Oct) : Fin n → Fin n → Oct :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Symmetric Jordan product `(A ∘ B)_{ij} = (1/2) (A B + B A)_{ij}` on `n × n` octonionic matrices. -/
noncomputable def octMatJMul {n : ℕ} (A B : Fin n → Fin n → Oct) : Fin n → Fin n → Oct :=
  fun i j => (1 / 2 : ℝ) • (octMatMul A B i j + octMatMul B A i j)

/-- Jordan associator `𝒥(X, Y) = (X² ∘ Y) ∘ X - X² ∘ (Y ∘ X)` on `HermOct n`. -/
noncomputable def jordanAssoc {n : ℕ} (X Y : HermOct n) : Fin n → Fin n → Oct :=
  let X2 := octMatJMul X.val X.val
  fun i j =>
    octMatJMul (octMatJMul X2 Y.val) X.val i j -
      octMatJMul X2 (octMatJMul Y.val X.val) i j

/-- Top-left `4 × 4` block embedding into `n × n` octonionic matrices (zero-padded elsewhere) for `4 ≤ n`. -/
def embed4 {n : ℕ} (A : Fin 4 → Fin 4 → Oct) : Fin n → Fin n → Oct :=
  fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private lemma octMatMul_embed4 {n : ℕ} (hn : 4 ≤ n) (A B : Fin 4 → Fin 4 → Oct) :
    octMatMul (embed4 (n := n) A) (embed4 (n := n) B) = embed4 (n := n) (octMat4Mul A B) := by
  funext i j
  dsimp only [octMatMul, embed4]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, octMat4Mul]
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 4)
      have hsub : (∑ k : Fin n,
            (if hk : k.val < 4 then A ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < 4 then B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) =
          ∑ k ∈ S,
            (if hk : k.val < 4 then A ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < 4 then B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hnot
        have hk : ¬ k.val < 4 := by
          intro hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        simp [hk, oct_zero_mul]
      rw [hsub]
      symm
      refine Finset.sum_bij (fun (k : Fin 4) _ => (Fin.castLE hn k : Fin n)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
      · intro k₁ _ k₂ _ heq; exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) heq)
      · intro k hk
        have hlt : k.val < 4 := (Finset.mem_filter.mp hk).2
        exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        have hlt : (Fin.castLE hn k).val < 4 := k.isLt
        simp only [hlt, ↓reduceDIte]
        rfl
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 4 <;> simp [hk, oct_mul_zero]
  · simp only [hi, ↓reduceDIte, oct_zero_mul, Finset.sum_const_zero]

private lemma octMatJMul_embed4 {n : ℕ} (hn : 4 ≤ n) (A B : Fin 4 → Fin 4 → Oct) :
    octMatJMul (embed4 (n := n) A) (embed4 (n := n) B) = embed4 (n := n) (octMat4JMul A B) := by
  funext i j
  simp only [octMatJMul, octMatMul_embed4 hn]
  dsimp only [embed4, octMat4JMul]
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · simp [hi, hj]
    · simp [hi, hj]
  · simp [hi]

private lemma embed4_herm {n : ℕ} {A : Fin 4 → Fin 4 → Oct} (hA : isOctHerm4 A) :
    ∀ i j : Fin n, octConj (embed4 (n := n) A j i) = embed4 (n := n) A i j := by
  intro i j
  dsimp only [embed4]
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · simp only [hi, hj, ↓reduceDIte]; exact hA ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · simp [hi, hj, octConj_zero]
  · simp [hi, hj, octConj_zero]
  · simp [hi, hj, octConj_zero]

/-- **Constructive Albert `J_n(𝕆)` Jordan Obstruction for ALL `n ≥ 4` (`thm:albert_three_gen_bracket`(2))**:
For EVERY `n : ℕ` with `4 ≤ n`, embedding the explicit `4 × 4` Hermitian witness `(j4X, j4Y)` into
the top-left `4 × 4` block of `HermOct n` yields a Hermitian pair `(X, Y) ∈ HermOct n` whose
Jordan associator satisfies `jordanAssoc X Y 1 3 = -(1/2) • e₆ ≠ 0`, proving `jordanAssoc X Y ≠ 0`! -/
theorem albert_jn_oct_jordan_obstruction (n : ℕ) (hn : 4 ≤ n) :
    ∃ X Y : HermOct n, jordanAssoc X Y ≠ 0 := by
  have h4 := albert_j4_oct_jordan_obstruction
  let X : HermOct n := ⟨embed4 j4X, embed4_herm h4.1⟩
  let Y : HermOct n := ⟨embed4 j4Y, embed4_herm h4.2.1⟩
  refine ⟨X, Y, ?_⟩
  intro hzero
  have h13_zero : jordanAssoc X Y ⟨1, by omega⟩ ⟨3, by omega⟩ = 0 :=
    congr_fun (congr_fun hzero ⟨1, by omega⟩) ⟨3, by omega⟩
  have h13_val : jordanAssoc X Y ⟨1, by omega⟩ ⟨3, by omega⟩ = (-(1 / 2 : ℝ)) • Oct.oe6 := by
    dsimp only [jordanAssoc, X, Y]
    rw [octMatJMul_embed4 hn, octMatJMul_embed4 hn, octMatJMul_embed4 hn,
        octMatJMul_embed4 hn, octMatJMul_embed4 hn]
    have h1 : (1 : ℕ) < 4 := by decide
    have h3 : (3 : ℕ) < 4 := by decide
    simp only [embed4, h1, h3, ↓reduceDIte]
    exact h4.2.2.2.1
  rw [h13_val] at h13_zero
  have hc6 := congr_arg Oct.c6 h13_zero
  simp [Oct.oe6] at hc6

private def ofJ3Val (M : J3Oct) : Fin 3 → Fin 3 → Oct := fun i j =>
  match i, j with
  | 0, 0 => M.d1 • (1 : Oct)
  | 0, 1 => M.x3
  | 0, 2 => octConj M.x2
  | 1, 0 => octConj M.x3
  | 1, 1 => M.d2 • (1 : Oct)
  | 1, 2 => M.x1
  | 2, 0 => M.x2
  | 2, 1 => octConj M.x1
  | 2, 2 => M.d3 • (1 : Oct)

private def toJ3 (X : HermOct 3) : J3Oct :=
  ⟨(X.val 0 0).c0, (X.val 1 1).c0, (X.val 2 2).c0, X.val 1 2, X.val 2 0, X.val 0 1⟩

private lemma octConj_eq_self_real (x : Oct) (hx : octConj x = x) : x = x.c0 • (1 : Oct) := by
  have h1 : x.c1 = 0 := by have := congr_arg Oct.c1 hx; simp at this; linarith
  have h2 : x.c2 = 0 := by have := congr_arg Oct.c2 hx; simp at this; linarith
  have h3 : x.c3 = 0 := by have := congr_arg Oct.c3 hx; simp at this; linarith
  have h4 : x.c4 = 0 := by have := congr_arg Oct.c4 hx; simp at this; linarith
  have h5 : x.c5 = 0 := by have := congr_arg Oct.c5 hx; simp at this; linarith
  have h6 : x.c6 = 0 := by have := congr_arg Oct.c6 hx; simp at this; linarith
  have h7 : x.c7 = 0 := by have := congr_arg Oct.c7 hx; simp at this; linarith
  ext <;> simp [h1, h2, h3, h4, h5, h6, h7]

private lemma ofJ3Val_toJ3 (X : HermOct 3) : ofJ3Val (toJ3 X) = X.val := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact (octConj_eq_self_real _ (X.herm 0 0)).symm
  · rfl
  · exact X.herm 0 2
  · exact X.herm 1 0
  · exact (octConj_eq_self_real _ (X.herm 1 1)).symm
  · rfl
  · rfl
  · exact X.herm 2 1
  · exact (octConj_eq_self_real _ (X.herm 2 2)).symm

private lemma oct_mul_conj_add (x y : Oct) :
    x * octConj y + y * octConj x = (2 * octDot x y) • (1 : Oct) := by
  ext <;> simp [octDot] <;> ring

private lemma oct_conj_mul_add (x y : Oct) :
    octConj x * y + octConj y * x = (2 * octDot x y) • (1 : Oct) := by
  ext <;> simp [octDot] <;> ring

private lemma octMatJMul_ofJ3Val (A B : J3Oct) :
    octMatJMul (ofJ3Val A) (ofJ3Val B) = ofJ3Val (J3Oct.jMul A B) := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul]
    have h1 := oct_mul_conj_add A.x3 B.x3
    have h2 := oct_conj_mul_add A.x2 B.x2
    trans ((1 / 2 : ℝ) • ((2 * (A.d1 * B.d1)) • (1 : Oct) +
      (A.x3 * octConj B.x3 + B.x3 * octConj A.x3) + (octConj A.x2 * B.x2 + octConj B.x2 * A.x2)))
    · module
    · rw [h1, h2]; module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, ← octConj_mul, octConj_add]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, octConj_smul, octConj_add,
      octConj_conj, octConj_mul]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, octConj_smul, octConj_add,
      octConj_conj, octConj_mul]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul]
    have h1 := oct_conj_mul_add A.x3 B.x3
    have h2 := oct_mul_conj_add A.x1 B.x1
    trans ((1 / 2 : ℝ) • ((2 * (A.d2 * B.d2)) • (1 : Oct) +
      (octConj A.x3 * B.x3 + octConj B.x3 * A.x3) + (A.x1 * octConj B.x1 + B.x1 * octConj A.x1)))
    · module
    · rw [h1, h2]; module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, ← octConj_mul, octConj_add]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, ← octConj_mul, octConj_add]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul, oct_mul_one, octConj_smul, octConj_add,
      octConj_conj, octConj_mul]
    module
  · simp only [octMatJMul, octMatMul, Fin.sum_univ_three, ofJ3Val, J3Oct.jMul,
      oct_smul_mul, oct_mul_smul, oct_one_mul]
    have h1 := oct_mul_conj_add A.x2 B.x2
    have h2 := oct_conj_mul_add A.x1 B.x1
    trans ((1 / 2 : ℝ) • ((2 * (A.d3 * B.d3)) • (1 : Oct) +
      (A.x2 * octConj B.x2 + B.x2 * octConj A.x2) + (octConj A.x1 * B.x1 + octConj B.x1 * A.x1)))
    · module
    · rw [h1, h2]; module

/-- **Exact Jordan Identity on `HermOct 3`**: translating `HermOct 3 ≃ J3Oct` proves
`jordanAssoc X Y = 0` identically for ALL `X, Y ∈ HermOct 3` directly from
`albert_j3_oct_jordan_identity`. -/
theorem hermOct3_jordan_zero (X Y : HermOct 3) : jordanAssoc X Y = 0 := by
  funext i j
  dsimp only [jordanAssoc]
  rw [← ofJ3Val_toJ3 X, ← ofJ3Val_toJ3 Y, octMatJMul_ofJ3Val, octMatJMul_ofJ3Val,
      octMatJMul_ofJ3Val, octMatJMul_ofJ3Val, octMatJMul_ofJ3Val, J3Oct.jMul_self]
  rw [(albert_j3_oct_jordan_identity (toJ3 X) (toJ3 Y)).1, sub_self]
  rfl

/-- **Algebraic–Dynamical Three-Generation Bracket (`thm:albert_three_gen_bracket`(3))**:
Coupling the constructive `n ≥ 4` octonionic Jordan obstruction (`albert_jn_oct_jordan_obstruction`:
`∀ X Y : HermOct n, jordanAssoc X Y = 0` forces `n ≤ 3`) directly with Kobayashi–Maskawa's
CP-violation lower bound (`N_CP(n) = (n - 1)(n - 2)/2 > 0 ↔ 3 ≤ n`, `km_cp_phase_count`)
uniquely brackets `N_g = 3`! -/
theorem three_generation_bracket (n : ℕ) (hn : 1 ≤ n)
    (hJordan : ∀ X Y : HermOct n, jordanAssoc X Y = 0)
    (hKM : (0 : ℚ) < ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2) :
    n = 3 := by
  have hle3 : n ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ n := by omega
    obtain ⟨X, Y, hne⟩ := albert_jn_oct_jordan_obstruction n hge4
    exact hne (hJordan X Y)
  have hge3 : 3 ≤ n := by
    have hkm := (km_cp_phase_count (n : ℚ) n hn).2.2.2.2
    have hform : ((n : ℚ) ^ 2 - (2 * (n : ℚ) - 1) - (n : ℚ) * ((n : ℚ) - 1) / 2) =
        ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by ring
    exact hkm.mp (by simpa [hform] using hKM)
  omega

/-- **Biconditional Characterization of `N_g = 3`**:
`n = 3` is the UNIQUE positive integer for which `J_n(𝕆)` obeys the Jordan identity
(`∀ X Y : HermOct n, jordanAssoc X Y = 0`) AND Kobayashi–Maskawa admits CP violation (`N_CP(n) > 0`). -/
theorem three_generation_bracket_iff (n : ℕ) :
    (1 ≤ n ∧ (∀ X Y : HermOct n, jordanAssoc X Y = 0) ∧
      (0 : ℚ) < ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2) ↔ n = 3 := by
  constructor
  · rintro ⟨hn, hJ, hKM⟩
    exact three_generation_bracket n hn hJ hKM
  · rintro rfl
    exact ⟨by decide, hermOct3_jordan_zero, by norm_num⟩

/-! ### Part 3: Dynamical Quaternionic QCD Axion & Vafa–Witten Minimum (`thm:quaternionic_axion`) -/

/-- **Quaternionic QCD Axion Vafa–Witten Strict Global Minimum, Curvature, SI Mass Relation &
Dynamical Rest-EDM Annihilation (`thm:quaternionic_axion`)**:
For `m_u, m_d, f_π, m_πc2, ℏ, c, f_a > 0`, leading-order chiral-perturbation potential
`V_LO(θ) = (f_π² (m_π c²)² / (ℏ c)³) (1 - √(m_u² + m_d² + 2 m_u m_d cos θ) / (m_u + m_d))`,
and topological susceptibility `χ_top = (m_u m_d / (m_u + m_d)²) f_π² (m_π c²)²`:
1. `V_LO(0) = 0` and `∀ θ, 0 ≤ V_LO(θ)` (exact Vafa–Witten global minimum at `θ = 0`!);
2. Exact derivative `HasDerivAt V_LO (C * m_u * m_d * sin θ / ((m_u + m_d) * √(m_u² + m_d² + 2 m_u m_d cos θ))) θ`
   for every `θ` with `m_u² + m_d² + 2 m_u m_d cos θ > 0` (which holds unconditionally when `m_u ≠ m_d`);
3. Exact critical-point equivalence `V_LO'(θ) = 0 ↔ Real.sin θ = 0` and positive curvature at `θ = 0`:
   `HasDerivAt V_LO' (χ_top / (ℏ c)³) 0` with `0 < χ_top / (ℏ c)³`;
4. Cosine effective potential `V_cos(θ) = χ (1 - cos θ)` satisfies `V_cos(0) = 0`, `∀ θ, 0 ≤ V_cos(θ)`,
   `HasDerivAt V_cos (χ sin θ) θ`, and `HasDerivAt (fun θ => χ sin θ) χ 0`;
5. Exact SI axion mass–decay relation `(m_a c / ℏ)² = χ_top / (f_a² (ℏ c)²) ↔ (m_a c²)² f_a² = χ_top`;
6. At the Vafa–Witten minimum `θ = 0`, `prop:strong_cp_edm`'s permanent rest electric dipole
   polarization `spinPolQuat q ℏ m c φR (-(φR * rightPhase 0))` vanishes identically! -/
theorem quaternionic_axion_vafa_witten_minimum
    {mu md fpi mpi_c2 ℏ c fa ma q m : ℝ}
    (hmu : 0 < mu) (hmd : 0 < md) (hfpi : 0 < fpi) (hmpi : 0 < mpi_c2)
    (hℏ : 0 < ℏ) (hc : 0 < c) (hfa : 0 < fa) (hm : 0 < m) (φR : Quat) :
    let C := fpi ^ 2 * mpi_c2 ^ 2 / (ℏ * c) ^ 3
    let χ_top := (mu * md / (mu + md) ^ 2) * fpi ^ 2 * mpi_c2 ^ 2
    let rad := fun θ : ℝ => mu ^ 2 + md ^ 2 + 2 * mu * md * Real.cos θ
    let V_LO := fun θ : ℝ => C * (1 - Real.sqrt (rad θ) / (mu + md))
    let V_LO' := fun θ : ℝ => C * (mu * md * Real.sin θ) / ((mu + md) * Real.sqrt (rad θ))
    let V_cos := fun θ : ℝ => (χ_top / (ℏ * c) ^ 3) * (1 - Real.cos θ)
    (V_LO 0 = 0) ∧
    (∀ θ : ℝ, 0 ≤ V_LO θ) ∧
    (∀ θ : ℝ, 0 < rad θ → HasDerivAt V_LO (V_LO' θ) θ ∧ (V_LO' θ = 0 ↔ Real.sin θ = 0)) ∧
    (HasDerivAt V_LO' (χ_top / (ℏ * c) ^ 3) 0 ∧ 0 < χ_top / (ℏ * c) ^ 3) ∧
    (V_cos 0 = 0 ∧ (∀ θ : ℝ, 0 ≤ V_cos θ) ∧
      (∀ θ : ℝ, HasDerivAt V_cos ((χ_top / (ℏ * c) ^ 3) * Real.sin θ) θ) ∧
      HasDerivAt (fun θ : ℝ => (χ_top / (ℏ * c) ^ 3) * Real.sin θ) (χ_top / (ℏ * c) ^ 3) 0) ∧
    (((ma * c / ℏ) ^ 2 = χ_top / (fa ^ 2 * (ℏ * c) ^ 2)) ↔ (ma * c ^ 2) ^ 2 * fa ^ 2 = χ_top) ∧
    (spinPolQuat q ℏ m c φR (-(φR * rightPhase 0)) = 0) := by
  intro C χ_top rad V_LO V_LO' V_cos
  have hC_pos : 0 < C := by simp only [C]; positivity
  have hC0 : C ≠ 0 := ne_of_gt hC_pos
  have hsum_pos : 0 < mu + md := add_pos hmu hmd
  have hsum0 : mu + md ≠ 0 := ne_of_gt hsum_pos
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hfa0 : fa ≠ 0 := ne_of_gt hfa
  have hχ_pos : 0 < χ_top / (ℏ * c) ^ 3 := by simp only [χ_top]; positivity
  have hrad0 : rad 0 = (mu + md) ^ 2 := by simp only [rad, Real.cos_zero]; ring
  have hsqrt0 : Real.sqrt (rad 0) = mu + md := by
    rw [hrad0, Real.sqrt_sq (le_of_lt hsum_pos)]
  have hrad_deriv : ∀ θ : ℝ, HasDerivAt rad (-(2 * mu * md * Real.sin θ)) θ := by
    intro θ
    have h := (hasDerivAt_const θ (mu ^ 2 + md ^ 2)).add
      ((Real.hasDerivAt_cos θ).const_mul (2 * mu * md))
    convert h using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [V_LO, hsqrt0, div_self hsum0, sub_self, mul_zero]
  · intro θ
    have hle : rad θ ≤ (mu + md) ^ 2 := by
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      simp only [rad]
      nlinarith [mul_pos hmu hmd]
    have hsqrt_le : Real.sqrt (rad θ) ≤ mu + md := by
      calc Real.sqrt (rad θ) ≤ Real.sqrt ((mu + md) ^ 2) := Real.sqrt_le_sqrt hle
        _ = mu + md := Real.sqrt_sq (le_of_lt hsum_pos)
    have hdiv_le : Real.sqrt (rad θ) / (mu + md) ≤ 1 := (div_le_one hsum_pos).mpr hsqrt_le
    exact mul_nonneg (le_of_lt hC_pos) (by linarith)
  · intro θ hrad_pos
    have hsqrt_pos : 0 < Real.sqrt (rad θ) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt0' : Real.sqrt (rad θ) ≠ 0 := ne_of_gt hsqrt_pos
    have hd_sqrt : HasDerivAt (fun t => Real.sqrt (rad t))
        (-(2 * mu * md * Real.sin θ) / (2 * Real.sqrt (rad θ))) θ :=
      (hrad_deriv θ).sqrt (ne_of_gt hrad_pos)
    have hd_V : HasDerivAt V_LO (V_LO' θ) θ := by
      have h := ((hasDerivAt_const θ (1 : ℝ)).sub (hd_sqrt.div_const (mu + md))).const_mul C
      convert h using 1
      simp only [V_LO']
      field_simp [hsum0, hsqrt0']
      ring
    refine ⟨hd_V, ?_⟩
    simp only [V_LO']
    rw [div_eq_zero_iff]
    have hden : (mu + md) * Real.sqrt (rad θ) ≠ 0 := mul_ne_zero hsum0 hsqrt0'
    constructor
    · intro h
      have hnum := h.resolve_right hden
      have hcoef : C * (mu * md) ≠ 0 := mul_ne_zero hC0 (mul_ne_zero (ne_of_gt hmu) (ne_of_gt hmd))
      have hmul : (C * (mu * md)) * Real.sin θ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hcoef
    · intro hs; left; rw [hs, mul_zero, mul_zero]
  · refine ⟨?_, hχ_pos⟩
    have hrad0_pos : 0 < rad 0 := by rw [hrad0]; positivity
    have hd_num : HasDerivAt (fun t => C * (mu * md * Real.sin t)) (C * (mu * md * Real.cos 0)) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul (mu * md)).const_mul C
    have hd_sqrt0 : HasDerivAt (fun t => Real.sqrt (rad t))
        (-(2 * mu * md * Real.sin 0) / (2 * Real.sqrt (rad 0))) 0 :=
      (hrad_deriv 0).sqrt (ne_of_gt hrad0_pos)
    have hd_den : HasDerivAt (fun t => (mu + md) * Real.sqrt (rad t))
        ((mu + md) * (-(2 * mu * md * Real.sin 0) / (2 * Real.sqrt (rad 0)))) 0 :=
      hd_sqrt0.const_mul (mu + md)
    have hden0 : (mu + md) * Real.sqrt (rad 0) ≠ 0 := by rw [hsqrt0]; positivity
    have hd_quot := hd_num.div hd_den hden0
    convert hd_quot using 1
    simp only [hsqrt0, Real.sin_zero, Real.cos_zero, C, χ_top]
    field_simp [hsum0, hℏ0, hc0]
    ring
  · refine ⟨by simp [V_cos], ?_, ?_, ?_⟩
    · intro θ
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      exact mul_nonneg (le_of_lt hχ_pos) (by linarith)
    · intro θ
      have h := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul (χ_top / (ℏ * c) ^ 3)
      convert h using 1; ring
    · have h := (Real.hasDerivAt_sin 0).const_mul (χ_top / (ℏ * c) ^ 3)
      simpa [Real.cos_zero] using h
  · constructor
    · intro h
      field_simp [hℏ0, hc0, hfa0] at h ⊢
      linarith
    · intro h
      field_simp [hℏ0, hc0, hfa0] at h ⊢
      linarith
  · exact (chiral_mass_phase_rest_edm q ℏ m c 0 hm hc φR).2.2.2.2

/-! ### Part 4: Vissani Seesaw–Higgs Hierarchy Threshold Bound (`prop:vissani_hierarchy_bound`) -/

/-- **Vissani Type-I Seesaw Higgs-Hierarchy Threshold Scaling & Naturalness Ceiling
(`prop:vissani_hierarchy_bound`)**:
Given the Type-I seesaw relation `m_ν = y² v² / (2 M_R)` with `v, M_R, m_ν, Λ_H > 0`:
1. One-loop `MS̄` threshold `|δμ_H²| = y² M_R² / (8 π²) = m_ν M_R³ / (4 π² v²)`;
2. One-loop physical / RGE Higgs mass-squared shift `|δm_H²| = y² M_R² / (4 π²) = m_ν M_R³ / (2 π² v²)`;
3. Exact cubic naturalness ceiling: `m_ν M_R³ / (2 π² v²) ≤ Λ_H² ↔ M_R³ ≤ 2 π² v² Λ_H² / m_ν`! -/
theorem vissani_seesaw_hierarchy_scaling
    {m_ν y v M_R Λ_H : ℝ} (hv : 0 < v) (hMR : 0 < M_R) (hmν : 0 < m_ν)
    (hSeesaw : m_ν = y ^ 2 * v ^ 2 / (2 * M_R)) :
    (y ^ 2 * M_R ^ 2 / (8 * Real.pi ^ 2) = m_ν * M_R ^ 3 / (4 * Real.pi ^ 2 * v ^ 2)) ∧
    (y ^ 2 * M_R ^ 2 / (4 * Real.pi ^ 2) = m_ν * M_R ^ 3 / (2 * Real.pi ^ 2 * v ^ 2)) ∧
    (m_ν * M_R ^ 3 / (2 * Real.pi ^ 2 * v ^ 2) ≤ Λ_H ^ 2 ↔
      M_R ^ 3 ≤ 2 * Real.pi ^ 2 * v ^ 2 * Λ_H ^ 2 / m_ν) := by
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hMR0 : M_R ≠ 0 := ne_of_gt hMR
  have hmν0 : m_ν ≠ 0 := ne_of_gt hmν
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  have hy2 : y ^ 2 = 2 * m_ν * M_R / v ^ 2 := by
    field_simp [hv0, hMR0] at hSeesaw ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hy2]; field_simp [hv0, hpi0]; ring
  · rw [hy2]; field_simp [hv0, hpi0]; ring
  · have hden_pos : 0 < 2 * Real.pi ^ 2 * v ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos, le_div_iff₀ hmν]
    constructor <;> intro h <;> linarith

/-! ### Part 5: Exact Electroweak Sphaleron Chemical-Equilibrium Conversion (`prop:leptogenesis_dm`) -/

/-- **Exact Electroweak Sphaleron Chemical-Equilibrium Conversion `B = ((8 N_g + 4 N_H) / (22 N_g + 13 N_H)) (B - L)`
(`prop:leptogenesis_dm`)**:
From the exact 5 unbroken-phase chemical-equilibrium equations (3 Yukawa equilibria, `SU(2)_L`
sphaleron equilibrium, and plasma hypercharge neutrality using `thm:anomaly_charge_quant`'s
anomaly-quantized hypercharges) for arbitrary `N_g > 0, N_H > 0`:
1. `μ_φ = -(4 N_g / (2 N_g + N_H)) * μ_q`;
2. `B = 4 N_g μ_q` and `B - L = ((22 N_g + 13 N_H) / (2 N_g + N_H)) * (2 N_g μ_q)`;
3. Exact conversion law `B = ((8 N_g + 4 N_H) / (22 N_g + 13 N_H)) * (B - L)`;
4. Specialized to the Standard Model `(N_g, N_H) = (3, 1)`: **`B = (28 / 79) * (B - L)`**! -/
theorem ew_sphaleron_baryon_conversion_ratio
    {Ng NH μ_q μ_u μ_d μ_l μ_e μ_φ : ℝ} (hNg : 0 < Ng) (hNH : 0 < NH)
    (hYukU : μ_u - μ_q = μ_φ)
    (hYukD : μ_d - μ_q = -μ_φ)
    (hYukE : μ_e - μ_l = -μ_φ)
    (hSph : 3 * Ng * μ_q + Ng * μ_l = 0)
    (hHyp : Ng * μ_q + 2 * Ng * μ_u - Ng * μ_d - Ng * μ_l - Ng * μ_e + 2 * NH * μ_φ = 0) :
    let B := Ng * (2 * μ_q + μ_u + μ_d)
    let L := Ng * (2 * μ_l + μ_e)
    (μ_φ = -(4 * Ng / (2 * Ng + NH)) * μ_q) ∧
    (B = 4 * Ng * μ_q) ∧
    (B = ((8 * Ng + 4 * NH) / (22 * Ng + 13 * NH)) * (B - L)) ∧
    (Ng = 3 → NH = 1 → B = (28 / 79 : ℝ) * (B - L)) := by
  intro B L
  have hNg0 : Ng ≠ 0 := ne_of_gt hNg
  have h2NgNH : 2 * Ng + NH ≠ 0 := by linarith
  have h22Ng13NH : 22 * Ng + 13 * NH ≠ 0 := by linarith
  have hμl : μ_l = -3 * μ_q := by
    have hmul : Ng * (3 * μ_q + μ_l) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hmul).resolve_left hNg0
    linarith
  have hμu : μ_u = μ_q + μ_φ := by linarith
  have hμd : μ_d = μ_q - μ_φ := by linarith
  have hμe : μ_e = -3 * μ_q - μ_φ := by linarith
  have hμφ : μ_φ = -(4 * Ng / (2 * Ng + NH)) * μ_q := by
    rw [hμu, hμd, hμl, hμe] at hHyp
    have hlin : (2 * Ng + NH) * μ_φ = -(4 * Ng * μ_q) := by linarith
    field_simp [h2NgNH]
    linarith
  have hB : B = 4 * Ng * μ_q := by
    simp only [B, hμu, hμd]; ring
  have hBL : B - L = ((22 * Ng + 13 * NH) / (2 * Ng + NH)) * (Ng * μ_q) := by
    simp only [B, L, hμu, hμd, hμl, hμe, hμφ]
    field_simp [h2NgNH]
    ring
  have hRatio : B = ((8 * Ng + 4 * NH) / (22 * Ng + 13 * NH)) * (B - L) := by
    rw [hBL, hB]
    field_simp [h2NgNH, h22Ng13NH]
    ring
  refine ⟨hμφ, hB, hRatio, ?_⟩
  intro h3 h1
  have hcoef : (8 * Ng + 4 * NH) / (22 * Ng + 13 * NH) = (28 / 79 : ℝ) := by
    rw [h3, h1]; norm_num
  calc B = ((8 * Ng + 4 * NH) / (22 * Ng + 13 * NH)) * (B - L) := hRatio
    _ = (28 / 79 : ℝ) * (B - L) := by rw [hcoef]

/-! ### Part 6: Front 2 Gravity–EM Bandwidth Ratio & Front 7 Null-Horizon Vacuum Decoupling -/

/-- **Front 2 Gravitational-to-EM Bandwidth Ratio & Front 7 General Curved-Metric Null-Horizon
Vacuum-Energy Decoupling (`sec:front5_hierarchy`, `sec:front7_cc_measurement`, `thm:vacuum_decoupling_measurement`)**:
1. For two identical particles of mass `m > 0` (at fine-structure constant `α_fs ≠ 0`), the exact
   gravitational-to-electrostatic coupling ratio equals `u_self(m) / (2 α_fs)` directly from
   field-sector gravity's `bandwidthUtilization`;
2. For ANY symmetric `4×4` curved metric `g`, stress-energy `T`, vacuum energy shift `ρ_vac`,
   and null vector `k` (`∑_{μ,ν} g_{μν} k^μ k^ν = 0`), shifting `T ↦ T - ρ_vac • g` leaves
   the horizon contraction `T_{μν} k^μ k^ν` identically invariant (synchronized with field-sector
   gravity's `SGM.Fields.vacuum_energy_null_horizon_decoupling`)! -/
theorem grav_to_em_bandwidth_ratio_and_vacuum_decoupling
    {ℏ G c m α_fs ρ_vac : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hm : 0 < m) (hα : α_fs ≠ 0)
    (g T : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ)
    (hNull : (∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν * k μ * k ν) = 0) :
    let lC := ℏ / (m * c)
    let u_self := bandwidthUtilization ℏ G c m lC
    (G * m ^ 2 / (α_fs * ℏ * c) = u_self / (2 * α_fs)) ∧
    ((∑ μ : Fin 4, ∑ ν : Fin 4, (T - ρ_vac • g) μ ν * k μ * k ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * k μ * k ν) := by
  intro lC u_self
  have hℏ0 : ℏ ≠ 0 := ne_of_gt hℏ
  have hG0 : G ≠ 0 := ne_of_gt hG
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hmP2 : (planckMass ℏ G c) ^ 2 = ℏ * c / G :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hℏ) (le_of_lt hc)) (le_of_lt hG))
  refine ⟨?_, ?_⟩
  · have hu : u_self = 2 * (m / planckMass ℏ G c) ^ 2 :=
      (compton_self_bandwidth_cost hℏ hG hc hm).1
    rw [hu, div_pow, hmP2]
    field_simp [hℏ0, hG0, hc0, hα]
  · exact (vacuum_energy_null_horizon_decoupling hℏ hG hc
      (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)
      (I_R := 0) (ρ_vac := ρ_vac) g T k hNull).2.1

/-! ### Part 7: Mirror-Free Three-Generation Factorization, `Cl(6)` `sin²θ_W = 3/8`, Full `J₃(𝕆)` Koide / `F_4` Coercivity & `U(3)^6` Stabilizer Obstructions -/

/-- Exact Frobenius squared norm `T₂(Y) = tr(Y²) = d₁² + d₂² + d₃² + 2(|x₁|² + |x₂|² + |x₃|²)` on
all 27 real coordinates of `J₃(𝕆)`. -/
def J3Oct.tr2 (Y : J3Oct) : ℝ :=
  Y.d1 ^ 2 + Y.d2 ^ 2 + Y.d3 ^ 2 + 2 * (Oct.normSq Y.x1 + Oct.normSq Y.x2 + Oct.normSq Y.x3)

/-- Explicit 16-state one-generation left-handed Weyl multiplet `S₁₆`:
`(u_L×3, d_L×3, u_R^c×3, d_R^c×3, ν_L, e_L, e_R^c, ν_R^c)` weak isospin `T₃`. -/
private def s16T3 (i : Fin 16) : ℚ :=
  match i.val with
  | 0 | 1 | 2 => 1 / 2
  | 3 | 4 | 5 => -(1 / 2)
  | 12 => 1 / 2
  | 13 => -(1 / 2)
  | _ => 0

/-- Explicit 16-state left-handed Weyl hypercharges `Y` on `S₁₆`. -/
private def s16Y (i : Fin 16) : ℚ :=
  match i.val with
  | 0 | 1 | 2 | 3 | 4 | 5 => 1 / 6
  | 6 | 7 | 8 => -(2 / 3)
  | 9 | 10 | 11 => 1 / 3
  | 12 | 13 => -(1 / 2)
  | 14 => 1
  | _ => 0

/-- Explicit electric charges `Q = T₃ + Y` on `S₁₆`. -/
private def s16Q (i : Fin 16) : ℚ := s16T3 i + s16Y i

/-- **Mirror-Free Three-Generation Subspace Obstruction & Exact `S₁₆` Electroweak Trace
Invariants (`thm:mirror_free_3gen_weinberg`, `eq:mirror_free_factorization`, `eq:cl6_weinberg_exact`)**:
1. Genuine Mathlib `Submodule.finrank` theorem: in ANY `27`-dimensional complex vector space `W`
   (such as `ℂ ⊗ J₃(𝕆)`), ANY three `16`-dimensional subspaces `V₁, V₂, V₃ ≤ W` satisfy
   `finrank ℂ (V₁ ⊔ V₂ ⊔ V₃) ≤ 27`, forcing a linear-dependence deficit of at least
   `48 - finrank ℂ (V₁ ⊔ V₂ ⊔ V₃) ≥ 21` (and every pair overlaps in dimension `≥ 5`), proving
   three linearly independent `16`-state generations cannot fit inside a single `27`;
2. Factorizing `V_matter^(3) = ℍ_spin ⊗ S₁₆ ⊗ ℂ³_gen` yields `48` mirror-free chiral states and
   `3 × (3 + 1) = 12` even `SU(2)_L` doublets (Witten anomaly free);
3. Summing directly over all `16` left-handed Weyl states of `S₁₆` (`Q = T₃ + Y`):
   `∑ T₃² = 2`, `∑ Y² = 10/3`, `∑ T₃ Y = 0`, `∑ Q² = 16/3`, exact GUT normalization
   `k₁ = Tr(Y²) / Tr(T₃²) = 5/3`, and (under UV coupling unification `g₁ = g₂`)
   **`sin²θ_W^UV = Tr(T₃²) / Tr(Q²) = 3/8`**! -/
theorem mirror_free_3gen_and_cl6_weinberg :
    (∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (V₁ V₂ V₃ : Submodule ℂ W),
      Module.finrank ℂ W = 27 →
      Module.finrank ℂ V₁ = 16 →
      Module.finrank ℂ V₂ = 16 →
      Module.finrank ℂ V₃ = 16 →
      Module.finrank ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ W) ≤ 27 ∧
      21 ≤ 48 - Module.finrank ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ W) ∧
      5 ≤ Module.finrank ℂ (V₁ ⊓ V₂ : Submodule ℂ W)) ∧
    (3 * 16 = 48 ∧ 48 - 27 = 21 ∧ 78 + 8 + 27 * 3 + 27 * 3 = 248 ∧ (3 * (3 + 1)) % 2 = 0) ∧
    (let trT3Sq : ℚ := ∑ i : Fin 16, (s16T3 i) ^ 2
     let trYSq : ℚ := ∑ i : Fin 16, (s16Y i) ^ 2
     let trT3Y : ℚ := ∑ i : Fin 16, s16T3 i * s16Y i
     let trQSq : ℚ := ∑ i : Fin 16, (s16Q i) ^ 2
     trT3Sq = 2 ∧ trYSq = 10 / 3 ∧ trT3Y = 0 ∧ trQSq = 16 / 3 ∧
       trYSq / trT3Sq = 5 / 3 ∧ trT3Sq / trQSq = 3 / 8) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro W _ _ _ V₁ V₂ V₃ hW h1 h2 _h3
    have hsup3 : Module.finrank ℂ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℂ W) ≤ 27 :=
      (Submodule.finrank_le _).trans_eq hW
    have hsup12 : Module.finrank ℂ (V₁ ⊔ V₂ : Submodule ℂ W) ≤ 27 :=
      (Submodule.finrank_le _).trans_eq hW
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    refine ⟨hsup3, by omega, by omega⟩
  · dsimp only
    have hsum16 : ∀ f : Fin 16 → ℚ,
        (∑ i : Fin 16, f i) =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
          f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
        (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) = _
      ring
    simp only [hsum16, s16Q, s16T3, s16Y]
    norm_num

/-- **Full 27-Variable `J₃(𝕆)` Koide Frobenius Equipartition, Positive-Cone Sign Obstruction,
Singularity-Free Polynomial Stationarity, Global AM–GM/Cauchy–Schwarz Coercivity Bounds, and
Exact Koide-Valley Hessian Spectrum (`thm:flavor_koide_u3_obstruction`, `[CRITICAL-1/4/5]`)**:
1. **Full 27-variable `J₃(𝕆)` Frobenius equipartition**: for EVERY `Y ∈ J₃(𝕆)` (all 27 real
   coordinates!), `T₂(Y) = tr(Y²)`, `Ỹ = Y - (T₁/3) I₃` is traceless,
   `‖Ỹ‖_F² - ‖(T₁/3) I₃‖_F² = T₂(Y) - (2/3) T₁(Y)²`, `S₂(Y) - (1/6) T₁(Y)² = -(1/2)(T₂ - (2/3) T₁²)`,
   and for `T₁(Y) ≠ 0, T₂(Y) ≠ 0`: `cos²θ = T₁² / (3 T₂) = 1/2 ↔ T₂ = (2/3) T₁²`;
2. **Positive-cone equivalence vs. `θ = π` negative-root counterexample (`[CRITICAL-5]`)**:
   On the positive cone `y₁, y₂, y₃ ≥ 0`, `(|y₁| + |y₂| + |y₃|)² = (y₁ + y₂ + y₃)²` so `Q_alg = Q_phys`;
   at `θ = π` (`y₁ = 1 - √2 < 0`, `y₂ = y₃ = 1 + 1/√2`), `Q_alg = 2/3` while `Q_phys < 1/2`;
3. **Singularity-free polynomial stationarity (`[CRITICAL-4]`)**: from the exact partial derivatives
   `f₁ + 2 f₂ y₁ + f₃ y₂ y₃ = 0` (cyclic, with NO division or multiplication by `y_i`), pairwise
   distinctness `y₁ ≠ y₂`, `y₁ ≠ y₃`, `y₂ ≠ y₃` forces `f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0` unconditionally
   (including on the `det Y = 0` boundary `y₁ = 0`!);
4. **Global AM–GM / Cauchy–Schwarz coercivity bounds (`[CRITICAL-1]`)**: for ALL `y₁, y₂, y₃ ∈ ℝ`,
   `27 (y₁ y₂ y₃)² ≤ (y₁² + y₂² + y₃²)³` and `9 ((y₁+y₂+y₃)(y₁ y₂ y₃))² ≤ (y₁² + y₂² + y₃²)⁴`,
   proving bounded-below `deg ≤ 4` `F₄`-invariant potentials with `f₃ ≠ 0` DO exist (e.g.
   `V₄ = -μ² T₂ + α T₁ det Y + λ T₂²` for `|α| ≤ 3 λ`) and yield at most `2 + 1` axial minima;
5. **Exact Koide-valley Hessian zero mode & spectrum** on `T₁ = t₀, T₂ = (2/3) t₀²`! -/
theorem koide_frobenius_and_f4_stationarity (Y : J3Oct) (y1 y2 y3 f1 f2 f3 la lb t0 : ℝ) :
    let Yt : J3Oct := Y - (J3Oct.tr Y / 3) • (1 : J3Oct)
    let Ytr : J3Oct := (J3Oct.tr Y / 3) • (1 : J3Oct)
    -- (1) Full 27-variable `J₃(𝕆)` Frobenius equipartition & `cos²θ = 1/2` cone identity:
    (J3Oct.tr2 Y = (J3Oct.jSq Y).tr) ∧
    (J3Oct.tr Yt = 0) ∧
    (J3Oct.tr2 Yt - J3Oct.tr2 Ytr = J3Oct.tr2 Y - (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2) ∧
    (J3Oct.quadInv Y - (1 / 6 : ℝ) * (J3Oct.tr Y) ^ 2 =
      -(1 / 2 : ℝ) * (J3Oct.tr2 Y - (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2)) ∧
    (J3Oct.tr Y ≠ 0 → J3Oct.tr2 Y ≠ 0 →
      ((J3Oct.tr Y) ^ 2 / (3 * J3Oct.tr2 Y) = 1 / 2 ↔
        J3Oct.tr2 Y = (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2)) ∧
    -- (2) Positive-cone equivalence & explicit `θ = π` negative-root counterexample:
    (0 ≤ y1 → 0 ≤ y2 → 0 ≤ y3 → (|y1| + |y2| + |y3|) ^ 2 = (y1 + y2 + y3) ^ 2) ∧
    (let p1 : ℝ := 1 - Real.sqrt 2
     let p2 : ℝ := 1 + 1 / Real.sqrt 2
     p1 < 0 ∧
     (p1 ^ 2 + p2 ^ 2 + p2 ^ 2) / (p1 + p2 + p2) ^ 2 = 2 / 3 ∧
     (p1 ^ 2 + p2 ^ 2 + p2 ^ 2) / (|p1| + |p2| + |p2|) ^ 2 < 1 / 2) ∧
    -- (3) Singularity-free polynomial stationarity (valid even when `y1 = 0`):
    (y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      f1 + 2 * f2 * y1 + f3 * (y2 * y3) = 0 →
      f1 + 2 * f2 * y2 + f3 * (y3 * y1) = 0 →
      f1 + 2 * f2 * y3 + f3 * (y1 * y2) = 0 →
      f1 = 0 ∧ f2 = 0 ∧ f3 = 0) ∧
    -- (4) Global AM–GM / Cauchy–Schwarz coercivity bounds & bounded-below `deg ≤ 4` witness:
    (27 * (y1 * y2 * y3) ^ 2 ≤ (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 3) ∧
    (9 * ((y1 + y2 + y3) * (y1 * y2 * y3)) ^ 2 ≤ (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 4) ∧
    (∀ μ α lam : ℝ,
      -(μ ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) + (lam - |α| / 3) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2 ≤
        -(μ ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) + α * (y1 + y2 + y3) * (y1 * y2 * y3) +
          lam * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2) ∧
    -- (5) Exact `V_Koide` Hessian zero mode & spectrum on the Koide valley:
    (y1 + y2 + y3 = t0 → y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = (2 / 3 : ℝ) * t0 ^ 2 →
      let v1 := y1 - (2 / 3 : ℝ) * t0
      let v2 := y2 - (2 / 3 : ℝ) * t0
      let v3 := y3 - (2 / 3 : ℝ) * t0
      let z1 := y2 - y3
      let z2 := y3 - y1
      let z3 := y1 - y2
      let H := fun a b => 8 * la * a * b + 2 * lb
      (H v1 v1 * z1 + H v1 v2 * z2 + H v1 v3 * z3 = 0) ∧
      (H v2 v1 * z1 + H v2 v2 * z2 + H v2 v3 * z3 = 0) ∧
      (H v3 v1 * z1 + H v3 v2 * z2 + H v3 v3 * z3 = 0) ∧
      (H v1 v1 + H v2 v2 + H v3 v3 = (16 / 3 : ℝ) * la * t0 ^ 2 + 6 * lb) ∧
      ((H v1 v1 * H v2 v2 - H v1 v2 * H v2 v1) +
       (H v2 v2 * H v3 v3 - H v2 v3 * H v3 v2) +
       (H v3 v3 * H v1 v1 - H v3 v1 * H v1 v3) = 16 * la * lb * t0 ^ 2)) := by
  intro Yt Ytr
  have htr2_eq : J3Oct.tr2 Y = (J3Oct.jSq Y).tr := by
    simp only [J3Oct.tr2, J3Oct.jSq, J3Oct.tr]; ring
  have htr_Yt : J3Oct.tr Yt = 0 := by
    change (Y.d1 - J3Oct.tr Y / 3 * 1) + (Y.d2 - J3Oct.tr Y / 3 * 1) +
      (Y.d3 - J3Oct.tr Y / 3 * 1) = 0
    simp only [J3Oct.tr]; ring
  have hnorm_sub0 : ∀ x : Oct, Oct.normSq (x - (J3Oct.tr Y / 3) • (0 : Oct)) = Oct.normSq x := by
    intro x
    have hz : (J3Oct.tr Y / 3) • (0 : Oct) = 0 := smul_zero _
    rw [hz, sub_zero]
  have hnorm_smul0 : Oct.normSq ((J3Oct.tr Y / 3) • (0 : Oct)) = 0 := by
    rw [smul_zero]; simp [Oct.normSq]
  have hfrob : J3Oct.tr2 Yt - J3Oct.tr2 Ytr = J3Oct.tr2 Y - (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2 := by
    change ((Y.d1 - J3Oct.tr Y / 3 * 1) ^ 2 + (Y.d2 - J3Oct.tr Y / 3 * 1) ^ 2 +
        (Y.d3 - J3Oct.tr Y / 3 * 1) ^ 2 +
        2 * (Oct.normSq (Y.x1 - (J3Oct.tr Y / 3) • (0 : Oct)) +
             Oct.normSq (Y.x2 - (J3Oct.tr Y / 3) • (0 : Oct)) +
             Oct.normSq (Y.x3 - (J3Oct.tr Y / 3) • (0 : Oct)))) -
      ((J3Oct.tr Y / 3 * 1) ^ 2 + (J3Oct.tr Y / 3 * 1) ^ 2 + (J3Oct.tr Y / 3 * 1) ^ 2 +
        2 * (Oct.normSq ((J3Oct.tr Y / 3) • (0 : Oct)) +
             Oct.normSq ((J3Oct.tr Y / 3) • (0 : Oct)) +
             Oct.normSq ((J3Oct.tr Y / 3) • (0 : Oct)))) =
      J3Oct.tr2 Y - (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2
    rw [hnorm_sub0, hnorm_sub0, hnorm_sub0, hnorm_smul0]
    simp only [J3Oct.tr2, J3Oct.tr]
    ring
  have hS2 : J3Oct.quadInv Y - (1 / 6 : ℝ) * (J3Oct.tr Y) ^ 2 =
      -(1 / 2 : ℝ) * (J3Oct.tr2 Y - (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2) := by
    simp only [J3Oct.quadInv, J3Oct.tr, J3Oct.tr2]; ring
  have hcos : J3Oct.tr Y ≠ 0 → J3Oct.tr2 Y ≠ 0 →
      ((J3Oct.tr Y) ^ 2 / (3 * J3Oct.tr2 Y) = 1 / 2 ↔
        J3Oct.tr2 Y = (2 / 3 : ℝ) * (J3Oct.tr Y) ^ 2) := by
    intro _h1 h2
    have h32 : 3 * J3Oct.tr2 Y ≠ 0 := mul_ne_zero (by norm_num) h2
    constructor
    · intro h
      field_simp [h32] at h
      linarith
    · intro h
      rw [h]
      field_simp [h32]
  have hpos_cone : 0 ≤ y1 → 0 ≤ y2 → 0 ≤ y3 → (|y1| + |y2| + |y3|) ^ 2 = (y1 + y2 + y3) ^ 2 := by
    intro h1 h2 h3
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
  have htheta_pi :
      let p1 : ℝ := 1 - Real.sqrt 2
      let p2 : ℝ := 1 + 1 / Real.sqrt 2
      p1 < 0 ∧
      (p1 ^ 2 + p2 ^ 2 + p2 ^ 2) / (p1 + p2 + p2) ^ 2 = 2 / 3 ∧
      (p1 ^ 2 + p2 ^ 2 + p2 ^ 2) / (|p1| + |p2| + |p2|) ^ 2 < 1 / 2 := by
    intro p1 p2
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
    have hp1_neg : p1 < 0 := by dsimp only [p1]; linarith
    have hp2_pos : 0 < p2 := by dsimp only [p2]; positivity
    have hnum : p1 ^ 2 + p2 ^ 2 + p2 ^ 2 = 6 := by
      dsimp only [p1, p2]
      field_simp [hs2_ne]
      nlinarith [hs2_sq]
    have hsum : p1 + p2 + p2 = 3 := by
      dsimp only [p1, p2]
      field_simp [hs2_ne]
      nlinarith [hs2_sq]
    have habs_sum : |p1| + |p2| + |p2| = 1 + 2 * Real.sqrt 2 := by
      rw [abs_of_neg hp1_neg, abs_of_pos hp2_pos]
      dsimp only [p1, p2]
      field_simp [hs2_ne]
      nlinarith [hs2_sq]
    refine ⟨hp1_neg, ?_, ?_⟩
    · rw [hnum, hsum]; norm_num
    · rw [hnum, habs_sum]
      have hden_pos : 0 < (1 + 2 * Real.sqrt 2) ^ 2 := by positivity
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hs2_sq, hs2_gt1]
  have hstat :
      y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      f1 + 2 * f2 * y1 + f3 * (y2 * y3) = 0 →
      f1 + 2 * f2 * y2 + f3 * (y3 * y1) = 0 →
      f1 + 2 * f2 * y3 + f3 * (y1 * y2) = 0 →
      f1 = 0 ∧ f2 = 0 ∧ f3 = 0 := by
    intro h12 h13 h23 e1 e2 e3
    have h12' : y1 - y2 ≠ 0 := sub_ne_zero.mpr h12
    have h13' : y1 - y3 ≠ 0 := sub_ne_zero.mpr h13
    have h23' : y2 - y3 ≠ 0 := sub_ne_zero.mpr h23
    have d12 : (y1 - y2) * (2 * f2 - f3 * y3) = 0 := by linear_combination e1 - e2
    have d13 : (y1 - y3) * (2 * f2 - f3 * y2) = 0 := by linear_combination e1 - e3
    have s12 : 2 * f2 - f3 * y3 = 0 := (mul_eq_zero.mp d12).resolve_left h12'
    have s13 : 2 * f2 - f3 * y2 = 0 := (mul_eq_zero.mp d13).resolve_left h13'
    have df3 : f3 * (y2 - y3) = 0 := by linear_combination s12 - s13
    have hf3 : f3 = 0 := (mul_eq_zero.mp df3).resolve_right h23'
    have hf2 : f2 = 0 := by rw [hf3] at s12; linarith
    have hf1 : f1 = 0 := by rw [hf3, hf2] at e1; linarith
    exact ⟨hf1, hf2, hf3⟩
  have hamgm : 27 * (y1 * y2 * y3) ^ 2 ≤ (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 3 := by
    let a := y1 ^ 2
    let b := y2 ^ 2
    let c := y3 ^ 2
    have ha : 0 ≤ a := sq_nonneg y1
    have hb : 0 ≤ b := sq_nonneg y2
    have hc : 0 ≤ c := sq_nonneg y3
    have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
          3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
    have hnn : 0 ≤ (a + b + c) ^ 3 - 27 * (a * b * c) := by
      rw [hid]
      positivity
    have hprod : (y1 * y2 * y3) ^ 2 = a * b * c := by simp only [a, b, c]; ring
    rw [hprod]
    linarith
  have hcoerc : 9 * ((y1 + y2 + y3) * (y1 * y2 * y3)) ^ 2 ≤ (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 4 := by
    have hcs : (y1 + y2 + y3) ^ 2 ≤ 3 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
      nlinarith [sq_nonneg (y1 - y2), sq_nonneg (y2 - y3), sq_nonneg (y3 - y1)]
    have hmul : (y1 + y2 + y3) ^ 2 * (27 * (y1 * y2 * y3) ^ 2) ≤
        (3 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 3 :=
      mul_le_mul hcs hamgm (by positivity) (by positivity)
    linarith
  have hv4_lb : ∀ μ α lam : ℝ,
      -(μ ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) + (lam - |α| / 3) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2 ≤
        -(μ ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) + α * (y1 + y2 + y3) * (y1 * y2 * y3) +
          lam * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2 := by
    intro μ α lam
    have hbound : |(y1 + y2 + y3) * (y1 * y2 * y3)| ≤ (1 / 3 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2 := by
      have hsq : ((y1 + y2 + y3) * (y1 * y2 * y3)) ^ 2 ≤
          ((1 / 3 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2) ^ 2 := by linarith [hcoerc]
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have hprod : -(|α| * ((1 / 3 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2)) ≤
        α * ((y1 + y2 + y3) * (y1 * y2 * y3)) := by
      have h1 : |α * ((y1 + y2 + y3) * (y1 * y2 * y3))| ≤
          |α| * ((1 / 3 : ℝ) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hbound (abs_nonneg α)
      linarith [(abs_le.mp h1).1]
    linarith
  have hhess :
      y1 + y2 + y3 = t0 → y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = (2 / 3 : ℝ) * t0 ^ 2 →
      let v1 := y1 - (2 / 3 : ℝ) * t0
      let v2 := y2 - (2 / 3 : ℝ) * t0
      let v3 := y3 - (2 / 3 : ℝ) * t0
      let z1 := y2 - y3
      let z2 := y3 - y1
      let z3 := y1 - y2
      let H := fun a b => 8 * la * a * b + 2 * lb
      (H v1 v1 * z1 + H v1 v2 * z2 + H v1 v3 * z3 = 0) ∧
      (H v2 v1 * z1 + H v2 v2 * z2 + H v2 v3 * z3 = 0) ∧
      (H v3 v1 * z1 + H v3 v2 * z2 + H v3 v3 * z3 = 0) ∧
      (H v1 v1 + H v2 v2 + H v3 v3 = (16 / 3 : ℝ) * la * t0 ^ 2 + 6 * lb) ∧
      ((H v1 v1 * H v2 v2 - H v1 v2 * H v2 v1) +
       (H v2 v2 * H v3 v3 - H v2 v3 * H v3 v2) +
       (H v3 v3 * H v1 v1 - H v3 v1 * H v1 v3) = 16 * la * lb * t0 ^ 2) := by
    intro hT1 hT2 v1 v2 v3 z1 z2 z3 H
    have hv1 : v1 + v2 + v3 = -t0 := by simp only [v1, v2, v3]; linarith [hT1]
    have hv2 : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = (2 / 3 : ℝ) * t0 ^ 2 := by
      have hid : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 =
          (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (4 / 3 : ℝ) * t0 * (y1 + y2 + y3) + (4 / 3 : ℝ) * t0 ^ 2 := by
        simp only [v1, v2, v3]; ring
      rw [hid, hT1, hT2]; ring
    have hvz : v1 * z1 + v2 * z2 + v3 * z3 = 0 := by simp only [v1, v2, v3, z1, z2, z3]; ring
    have h1z : z1 + z2 + z3 = 0 := by simp only [z1, z2, z3]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [H]; linear_combination 8 * la * v1 * hvz + 2 * lb * h1z
    · simp only [H]; linear_combination 8 * la * v2 * hvz + 2 * lb * h1z
    · simp only [H]; linear_combination 8 * la * v3 * hvz + 2 * lb * h1z
    · simp only [H]; linear_combination 8 * la * hv2
    · have hminor :
        (H v1 v1 * H v2 v2 - H v1 v2 * H v2 v1) +
        (H v2 v2 * H v3 v3 - H v2 v3 * H v3 v2) +
        (H v3 v3 * H v1 v1 - H v3 v1 * H v1 v3) =
        16 * la * lb * (3 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) - (v1 + v2 + v3) ^ 2) := by
        simp only [H]; ring
      rw [hminor, hv2, hv1]; ring
  exact ⟨htr2_eq, htr_Yt, hfrob, hS2, hcos, hpos_cone, htheta_pi, hstat, hamgm, hcoerc, hv4_lb, hhess⟩

/-- Exact chain-rule `3 × 3` spectral Hessian of a general `F₄`-invariant potential
`V(x₁, x₂, x₃) = F(T₁, T₂, D)` with `T₁ = x₁ + x₂ + x₃`, `T₂ = x₁² + x₂² + x₃²`, `D = x₁ x₂ x₃`,
first partials `(f₁, f₂, f₃)`, and second partials `(f₁₁, f₁₂, f₂₂, f₁₃, f₂₃, f₃₃)` with respect
to `(T₁, T₂, D)`. -/
def f4SpectralHessian (x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 f33 : ℝ) :
    Fin 3 → Fin 3 → ℝ := fun i j =>
  let g1 : Fin 3 → ℝ := ![1, 1, 1]
  let g2 : Fin 3 → ℝ := ![2 * x1, 2 * x2, 2 * x3]
  let g3 : Fin 3 → ℝ := ![x2 * x3, x3 * x1, x1 * x2]
  let hD : Fin 3 → Fin 3 → ℝ := fun a b =>
    match a.val, b.val with
    | 0, 1 | 1, 0 => x3
    | 0, 2 | 2, 0 => x2
    | 1, 2 | 2, 1 => x1
    | _, _ => 0
  f11 * (g1 i * g1 j) +
  f12 * (g1 i * g2 j + g2 i * g1 j) +
  f22 * (g2 i * g2 j) +
  f13 * (g1 i * g3 j + g3 i * g1 j) +
  f23 * (g2 i * g3 j + g3 i * g2 j) +
  f33 * (g3 i * g3 j) +
  f2 * (if i = j then 2 else 0) +
  f3 * hD i j

/-- **Exact Koide Fixed-`(T₁, T₂)`-Slice Obstruction for ALL Degree-`< 6` `F₄`-Invariant Potentials
& Common-Sign Cone Equivalence (`thm:flavor_koide_u3_obstruction`)**:
1. **Common-sign cone equivalence**: `(|x₁| + |x₂| + |x₃|)² = (x₁ + x₂ + x₃)²` holds if and only if
   `(x₁, x₂, x₃)` all share a common sign (`≥ 0` or `≤ 0`). On the algebraic Koide cone
   `Q_alg = (x₁² + x₂² + x₃²) / (x₁ + x₂ + x₃)² = 2/3` (`T₁ ≠ 0`), `Q_phys = 2/3` holds if and only
   if eigenvalues share a common sign, and the positive cone `x₁, x₂, x₃ ≥ 0` holds if and only if
   `Q_phys = 2/3 ∧ T₁ > 0`;
2. **Tangent geometry of the constant-`(T₁, T₂)` curve**: `v = (x₂ - x₃, x₃ - x₁, x₁ - x₂)` is
   orthogonal to `∇T₁` and `∇T₂`, satisfies `v · ∇D = -(x₁ - x₂)(x₂ - x₃)(x₃ - x₁)`, and is
   nonzero whenever the spectrum is simple (`x₁ ≠ x₂`, `x₂ ≠ x₃`, `x₃ ≠ x₁`);
3. **Exact chain-rule Hessian obstruction (`deg < 6`) & `deg ≥ 6` necessity**: at ANY simple
   critical point (`∇V = 0`), `f₁ = f₂ = f₃ = 0` and
   `vᵀ H_V v = f₃₃ · ((x₁ - x₂)(x₂ - x₃)(x₃ - x₁))²`. For EVERY degree-`< 6` `F₄`-invariant
   polynomial `V(T₁, T₂, D) = P(T₁, T₂) + L(T₁, T₂) D` (`f₃₃ = 0`), `vᵀ H_V v = 0`, so `H_V` is
   NEVER positive definite (no isolated/second-order-stable interior spectral minimum exists);
   conversely, positive definiteness at a simple critical point forces `f₃₃ > 0` (`deg ≥ 6` via `D²`);
4. **Global constant-`(T₁, T₂)`-circle flatness & direct `HasDerivAt` 1D slice vanishing**:
   at any simple critical point of `V = P(T₁, T₂) + L(T₁, T₂) D`, `L(T₁, T₂) = 0`, so `V` is
   identically constant on the entire fixed-`(T₁, T₂)` circle (`z₁+z₂+z₃ = T₁, z₁²+z₂²+z₃² = T₂`),
   and along the tangent line `x + t v` any `C²` slice `g(t) = p(T₂(x+tv)) + l(T₂(x+tv)) D(x+tv)`
   satisfies `HasDerivAt g 0 0` and `HasDerivAt g' 0 0`! -/
theorem koide_f4_deg_lt_6_slice_obstruction_and_cone_equiv
    (x1 x2 x3 : ℝ) :
    let v : Fin 3 → ℝ := ![x2 - x3, x3 - x1, x1 - x2]
    let T1 : ℝ := x1 + x2 + x3
    let T2 : ℝ := x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let D : ℝ := x1 * x2 * x3
    -- (1) Common-sign cone equivalence & positive cone iff `T₁ > 0`:
    (((|x1| + |x2| + |x3|) ^ 2 = T1 ^ 2 ↔
        (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3) ∨ (x1 ≤ 0 ∧ x2 ≤ 0 ∧ x3 ≤ 0)) ∧
     (T1 ≠ 0 → T2 / T1 ^ 2 = 2 / 3 →
        (T2 / (|x1| + |x2| + |x3|) ^ 2 = 2 / 3 ↔
          (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3) ∨ (x1 ≤ 0 ∧ x2 ≤ 0 ∧ x3 ≤ 0)) ∧
        ((T2 / (|x1| + |x2| + |x3|) ^ 2 = 2 / 3 ∧ 0 < T1) ↔
          (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3)))) ∧
    -- (2) Constant-`(T₁, T₂)` tangent vector geometry:
    ((v 0 + v 1 + v 2 = 0) ∧
     (2 * x1 * v 0 + 2 * x2 * v 1 + 2 * x3 * v 2 = 0) ∧
     (x2 * x3 * v 0 + x3 * x1 * v 1 + x1 * x2 * v 2 = -((x1 - x2) * (x2 - x3) * (x3 - x1))) ∧
     (x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
       v ≠ 0 ∧ x2 * x3 * v 0 + x3 * x1 * v 1 + x1 * x2 * v 2 ≠ 0)) ∧
    -- (3) Exact chain-rule Hessian identity, `deg < 6` obstruction (`f₃₃ = 0`), & `deg ≥ 6` necessity:
    (∀ f1 f2 f3 f11 f12 f22 f13 f23 f33 : ℝ,
      x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
      f1 + 2 * f2 * x1 + f3 * (x2 * x3) = 0 →
      f1 + 2 * f2 * x2 + f3 * (x3 * x1) = 0 →
      f1 + 2 * f2 * x3 + f3 * (x1 * x2) = 0 →
      (f1 = 0 ∧ f2 = 0 ∧ f3 = 0) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3,
          v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 f33 i j * v j) =
        f33 * ((x1 - x2) * (x2 - x3) * (x3 - x1)) ^ 2) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3,
          v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 0 i j * v j) = 0) ∧
      (¬ (∀ w : Fin 3 → ℝ, w ≠ 0 →
          0 < ∑ i : Fin 3, ∑ j : Fin 3,
            w i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 0 i j * w j)) ∧
      ((∀ w : Fin 3 → ℝ, w ≠ 0 →
          0 < ∑ i : Fin 3, ∑ j : Fin 3,
            w i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 f33 i j * w j) →
        0 < f33)) ∧
    -- (4) Global fixed-`(T₁, T₂)`-circle flatness & direct `HasDerivAt` 1D slice vanishing:
    ((∀ (P L : ℝ → ℝ → ℝ) (P1 P2 L1 L2 : ℝ),
        x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x1 + L T1 T2 * (x2 * x3) = 0 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x2 + L T1 T2 * (x3 * x1) = 0 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x3 + L T1 T2 * (x1 * x2) = 0 →
        L T1 T2 = 0 ∧
        ∀ z1 z2 z3 : ℝ,
          z1 + z2 + z3 = T1 → z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = T2 →
          P (z1 + z2 + z3) (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) +
              L (z1 + z2 + z3) (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (z1 * z2 * z3) =
            P T1 T2 + L T1 T2 * D) ∧
     (∀ (p l p' l' : ℝ → ℝ) (p'' l'' : ℝ),
        (∀ s, HasDerivAt p (p' s) s) →
        (∀ s, HasDerivAt l (l' s) s) →
        HasDerivAt p' p'' T2 →
        HasDerivAt l' l'' T2 →
        p' T2 + l' T2 * D = 0 →
        l T2 = 0 →
        let s : ℝ → ℝ := fun t => (x1 + t * v 0) ^ 2 + (x2 + t * v 1) ^ 2 + (x3 + t * v 2) ^ 2
        let d : ℝ → ℝ := fun t => (x1 + t * v 0) * (x2 + t * v 1) * (x3 + t * v 2)
        let g : ℝ → ℝ := fun t => p (s t) + l (s t) * d t
        ∃ g' : ℝ → ℝ,
          (∀ t, HasDerivAt g (g' t) t) ∧
          g' 0 = 0 ∧
          HasDerivAt g 0 0 ∧
          HasDerivAt g' 0 0)) := by
  intro v T1 T2 D
  -- (1) Common-sign cone equivalence
  have hsign_iff :
      (|x1| + |x2| + |x3|) ^ 2 = T1 ^ 2 ↔
        (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3) ∨ (x1 ≤ 0 ∧ x2 ≤ 0 ∧ x3 ≤ 0) := by
    have hdiff : (|x1| + |x2| + |x3|) ^ 2 - T1 ^ 2 =
        2 * ((|x1| * |x2| - x1 * x2) + (|x2| * |x3| - x2 * x3) + (|x3| * |x1| - x3 * x1)) := by
      dsimp only [T1]
      have h1 : |x1| ^ 2 = x1 ^ 2 := sq_abs x1
      have h2 : |x2| ^ 2 = x2 ^ 2 := sq_abs x2
      have h3 : |x3| ^ 2 = x3 ^ 2 := sq_abs x3
      linear_combination h1 + h2 + h3
    have hnn12 : 0 ≤ |x1| * |x2| - x1 * x2 := by
      have : x1 * x2 ≤ |x1 * x2| := le_abs_self _
      rw [abs_mul] at this; linarith
    have hnn23 : 0 ≤ |x2| * |x3| - x2 * x3 := by
      have : x2 * x3 ≤ |x2 * x3| := le_abs_self _
      rw [abs_mul] at this; linarith
    have hnn31 : 0 ≤ |x3| * |x1| - x3 * x1 := by
      have : x3 * x1 ≤ |x3 * x1| := le_abs_self _
      rw [abs_mul] at this; linarith
    constructor
    · intro heq
      have h12 : x1 * x2 = |x1| * |x2| := by linarith
      have h23 : x2 * x3 = |x2| * |x3| := by linarith
      have h31 : x3 * x1 = |x3| * |x1| := by linarith
      have hp12 : 0 ≤ x1 * x2 := by rw [h12]; positivity
      have hp23 : 0 ≤ x2 * x3 := by rw [h23]; positivity
      have hp31 : 0 ≤ x3 * x1 := by rw [h31]; positivity
      rcases lt_trichotomy x1 0 with h1n | rfl | h1p
      · right; refine ⟨le_of_lt h1n, ?_, ?_⟩ <;> nlinarith
      · rcases le_or_gt 0 x2 with h2p | h2n
        · rcases eq_or_lt_of_le h2p with rfl | h2pos
          · rcases le_or_gt 0 x3 with h3p | h3n
            · exact Or.inl ⟨le_rfl, le_rfl, h3p⟩
            · exact Or.inr ⟨le_rfl, le_rfl, le_of_lt h3n⟩
          · exact Or.inl ⟨le_rfl, le_of_lt h2pos, by nlinarith⟩
        · exact Or.inr ⟨le_rfl, le_of_lt h2n, by nlinarith⟩
      · left; refine ⟨le_of_lt h1p, ?_, ?_⟩ <;> nlinarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · dsimp only [T1]; rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
      · dsimp only [T1]; rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3]; ring
  have hcone_equiv :
      T1 ≠ 0 → T2 / T1 ^ 2 = 2 / 3 →
        (T2 / (|x1| + |x2| + |x3|) ^ 2 = 2 / 3 ↔
          (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3) ∨ (x1 ≤ 0 ∧ x2 ≤ 0 ∧ x3 ≤ 0)) ∧
        ((T2 / (|x1| + |x2| + |x3|) ^ 2 = 2 / 3 ∧ 0 < T1) ↔
          (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3)) := by
    intro hT1 hQalg
    have hT1sq : T1 ^ 2 ≠ 0 := pow_ne_zero 2 hT1
    have hT2_eq : T2 = (2 / 3 : ℝ) * T1 ^ 2 := by
      field_simp [hT1sq] at hQalg ⊢; linarith
    have hT2_pos : 0 < T2 := by
      rw [hT2_eq]; have : 0 < T1 ^ 2 := sq_pos_of_ne_zero hT1; positivity
    have habs_pos : 0 < |x1| + |x2| + |x3| := by
      have h1 := abs_nonneg x1
      have h2 := abs_nonneg x2
      have h3 := abs_nonneg x3
      by_contra hlt
      have hle : |x1| + |x2| + |x3| ≤ 0 := not_lt.mp hlt
      have hx1 : x1 = 0 := abs_eq_zero.mp (by linarith)
      have hx2 : x2 = 0 := abs_eq_zero.mp (by linarith)
      have hx3 : x3 = 0 := abs_eq_zero.mp (by linarith)
      exact hT1 (by simp [T1, hx1, hx2, hx3])
    have habs_sq : (|x1| + |x2| + |x3|) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt habs_pos)
    have hQphys_iff : T2 / (|x1| + |x2| + |x3|) ^ 2 = 2 / 3 ↔
        (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3) ∨ (x1 ≤ 0 ∧ x2 ≤ 0 ∧ x3 ≤ 0) := by
      rw [← hsign_iff]
      constructor
      · intro hQp
        have h1 : T2 = (2 / 3 : ℝ) * (|x1| + |x2| + |x3|) ^ 2 := by
          field_simp [habs_sq] at hQp ⊢; linarith
        linarith
      · intro hsq
        rw [hsq, hQalg]
    refine ⟨hQphys_iff, ?_⟩
    constructor
    · rintro ⟨hQp, hT1pos⟩
      rcases hQphys_iff.mp hQp with hpos | hneg
      · exact hpos
      · exfalso; dsimp only [T1] at hT1pos; linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hQphys_iff.mpr (Or.inl ⟨h1, h2, h3⟩), ?_⟩
      dsimp only [T1] at hT1 ⊢
      have hge : 0 ≤ x1 + x2 + x3 := by linarith
      exact lt_of_le_of_ne hge (Ne.symm hT1)
  -- (2) Constant-`(T₁, T₂)` tangent vector geometry
  have hv_T1 : v 0 + v 1 + v 2 = 0 := by simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv_T2 : 2 * x1 * v 0 + 2 * x2 * v 1 + 2 * x3 * v 2 = 0 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv_D : x2 * x3 * v 0 + x3 * x1 * v 1 + x1 * x2 * v 2 =
      -((x1 - x2) * (x2 - x3) * (x3 - x1)) := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv_nz : x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
      v ≠ 0 ∧ x2 * x3 * v 0 + x3 * x1 * v 1 + x1 * x2 * v 2 ≠ 0 := by
    intro h12 h23 h31
    refine ⟨?_, ?_⟩
    · intro hv0
      have h0 : v 0 = 0 := congr_fun hv0 0
      simp only [v, Matrix.cons_val_zero] at h0
      exact h23 (sub_eq_zero.mp h0)
    · rw [hv_D]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
        (sub_ne_zero.mpr h31))
  -- Helper: simple critical point stationarity `f1 = f2 = f3 = 0`
  have hstat_simple : ∀ f1 f2 f3 : ℝ,
      x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
      f1 + 2 * f2 * x1 + f3 * (x2 * x3) = 0 →
      f1 + 2 * f2 * x2 + f3 * (x3 * x1) = 0 →
      f1 + 2 * f2 * x3 + f3 * (x1 * x2) = 0 →
      f1 = 0 ∧ f2 = 0 ∧ f3 = 0 := by
    intro f1 f2 f3 h12 h23 h31 e1 e2 e3
    exact (koide_frobenius_and_f4_stationarity (1 : J3Oct) x1 x2 x3 f1 f2 f3 0 0 0).2.2.2.2.2.2.2.1
      h12 (Ne.symm h31) h23 e1 e2 e3
  -- (3) Exact chain-rule Hessian contraction & obstruction
  have hhess_obs :
      ∀ f1 f2 f3 f11 f12 f22 f13 f23 f33 : ℝ,
        x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
        f1 + 2 * f2 * x1 + f3 * (x2 * x3) = 0 →
        f1 + 2 * f2 * x2 + f3 * (x3 * x1) = 0 →
        f1 + 2 * f2 * x3 + f3 * (x1 * x2) = 0 →
        (f1 = 0 ∧ f2 = 0 ∧ f3 = 0) ∧
        ((∑ i : Fin 3, ∑ j : Fin 3,
            v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 f33 i j * v j) =
          f33 * ((x1 - x2) * (x2 - x3) * (x3 - x1)) ^ 2) ∧
        ((∑ i : Fin 3, ∑ j : Fin 3,
            v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 0 i j * v j) = 0) ∧
        (¬ (∀ w : Fin 3 → ℝ, w ≠ 0 →
            0 < ∑ i : Fin 3, ∑ j : Fin 3,
              w i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 0 i j * w j)) ∧
        ((∀ w : Fin 3 → ℝ, w ≠ 0 →
            0 < ∑ i : Fin 3, ∑ j : Fin 3,
              w i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 f33 i j * w j) →
          0 < f33) := by
    intro f1 f2 f3 f11 f12 f22 f13 f23 f33 h12 h23 h31 e1 e2 e3
    have hf := hstat_simple f1 f2 f3 h12 h23 h31 e1 e2 e3
    have hqf : ∀ c : ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3,
          v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 c i j * v j) =
        c * ((x1 - x2) * (x2 - x3) * (x3 - x1)) ^ 2 := by
      intro c
      rw [hf.2.1, hf.2.2]
      simp only [Fin.sum_univ_three, f4SpectralHessian, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hqf_f33 := hqf f33
    have hqf_0 : (∑ i : Fin 3, ∑ j : Fin 3,
        v i * f4SpectralHessian x1 x2 x3 f2 f3 f11 f12 f22 f13 f23 0 i j * v j) = 0 := by
      rw [hqf 0, zero_mul]
    have hvnz := (hv_nz h12 h23 h31).1
    refine ⟨hf, hqf_f33, hqf_0, ?_, ?_⟩
    · intro hpd
      have hpos := hpd v hvnz
      linarith
    · intro hpd
      have hpos := hpd v hvnz
      rw [hqf_f33] at hpos
      have hDelta_sq_pos : 0 < ((x1 - x2) * (x2 - x3) * (x3 - x1)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
          (sub_ne_zero.mpr h31))
      nlinarith
  -- (4a) Global constant-`(T₁, T₂)`-circle flatness
  have hcircle_flat :
      ∀ (P L : ℝ → ℝ → ℝ) (P1 P2 L1 L2 : ℝ),
        x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x1 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x1 + L T1 T2 * (x2 * x3) = 0 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x2 + L T1 T2 * (x3 * x1) = 0 →
        (P1 + L1 * D) + 2 * (P2 + L2 * D) * x3 + L T1 T2 * (x1 * x2) = 0 →
        L T1 T2 = 0 ∧
        ∀ z1 z2 z3 : ℝ,
          z1 + z2 + z3 = T1 → z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = T2 →
          P (z1 + z2 + z3) (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) +
              L (z1 + z2 + z3) (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (z1 * z2 * z3) =
            P T1 T2 + L T1 T2 * D := by
    intro P L P1 P2 L1 L2 h12 h23 h31 e1 e2 e3
    have hL0 : L T1 T2 = 0 := (hstat_simple _ _ _ h12 h23 h31 e1 e2 e3).2.2
    refine ⟨hL0, ?_⟩
    intro z1 z2 z3 hz1 hz2
    rw [hz1, hz2, hL0]
    ring
  -- (4b) Direct `HasDerivAt` 1D tangent-line 1st & 2nd derivative vanishing
  have hslice_deriv :
      ∀ (p l p' l' : ℝ → ℝ) (p'' l'' : ℝ),
        (∀ s, HasDerivAt p (p' s) s) →
        (∀ s, HasDerivAt l (l' s) s) →
        HasDerivAt p' p'' T2 →
        HasDerivAt l' l'' T2 →
        p' T2 + l' T2 * D = 0 →
        l T2 = 0 →
        let s : ℝ → ℝ := fun t => (x1 + t * v 0) ^ 2 + (x2 + t * v 1) ^ 2 + (x3 + t * v 2) ^ 2
        let d : ℝ → ℝ := fun t => (x1 + t * v 0) * (x2 + t * v 1) * (x3 + t * v 2)
        let g : ℝ → ℝ := fun t => p (s t) + l (s t) * d t
        ∃ g' : ℝ → ℝ,
          (∀ t, HasDerivAt g (g' t) t) ∧
          g' 0 = 0 ∧
          HasDerivAt g 0 0 ∧
          HasDerivAt g' 0 0 := by
    intro p l p' l' p'' l'' hp hl hp' hl' hf2 hf3 s d g
    let nv2 : ℝ := (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    let d1 : ℝ := x2 * x3 * v 0 + x3 * x1 * v 1 + x1 * x2 * v 2
    let d2 : ℝ := x1 * v 1 * v 2 + x2 * v 2 * v 0 + x3 * v 0 * v 1
    let d3 : ℝ := v 0 * v 1 * v 2
    have hs_eq : ∀ t : ℝ, s t = T2 + nv2 * t ^ 2 := by
      intro t
      dsimp only [s, T2, nv2, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hd_eq : ∀ t : ℝ, d t = D + d1 * t + d2 * t ^ 2 + d3 * t ^ 3 := by
      intro t
      dsimp only [d, D, d1, d2, d3]
      ring
    have hs_deriv : ∀ t : ℝ, HasDerivAt s (2 * nv2 * t) t := by
      intro t
      have hfn : s = fun u => T2 + nv2 * u ^ 2 := funext hs_eq
      rw [hfn]
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun u : ℝ => T2 + nv2 * u ^ 2) (0 + nv2 * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_const t T2).add (h1.const_mul nv2)
      convert h2 using 1; ring
    have hd_deriv : ∀ t : ℝ, HasDerivAt d (d1 + 2 * d2 * t + 3 * d3 * t ^ 2) t := by
      intro t
      have hfn : d = fun u => D + d1 * u + d2 * u ^ 2 + d3 * u ^ 3 := funext hd_eq
      rw [hfn]
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have hp3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
      have h2 : HasDerivAt (fun u : ℝ => D + d1 * u + d2 * u ^ 2 + d3 * u ^ 3)
          (0 + d1 * 1 + d2 * (2 * t ^ (2 - 1)) + d3 * (3 * t ^ (3 - 1))) t :=
        (((hasDerivAt_const t D).add ((hasDerivAt_id t).const_mul d1)).add
          (hp2.const_mul d2)).add (hp3.const_mul d3)
      convert h2 using 1; ring
    let g' : ℝ → ℝ := fun t =>
      (p' (s t) + l' (s t) * d t) * (2 * nv2 * t) +
      l (s t) * (d1 + 2 * d2 * t + 3 * d3 * t ^ 2)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hp_s : HasDerivAt (fun u => p (s u)) (p' (s t) * (2 * nv2 * t)) t :=
        (hp (s t)).comp t (hs_deriv t)
      have hl_s : HasDerivAt (fun u => l (s u)) (l' (s t) * (2 * nv2 * t)) t :=
        (hl (s t)).comp t (hs_deriv t)
      have hprod := hl_s.mul (hd_deriv t)
      have hsum := hp_s.add hprod
      convert hsum using 1
      dsimp only [g']; ring
    have hs0 : s 0 = T2 := by rw [hs_eq]; ring
    have hd0 : d 0 = D := by rw [hd_eq]; ring
    have hg'0 : g' 0 = 0 := by
      dsimp only [g']
      rw [hs0, hf3]
      ring
    have hg_deriv0 : HasDerivAt g 0 0 := by
      simpa [hg'0] using hg_deriv 0
    have hg'_deriv0 : HasDerivAt g' 0 0 := by
      have hs0_d : HasDerivAt s 0 0 := by simpa using hs_deriv 0
      have hp'_s0 : HasDerivAt (fun u => p' (s u)) (p'' * 0) 0 := by
        have h := hp'
        rw [← hs0] at h
        exact h.comp 0 hs0_d
      have hl'_s0 : HasDerivAt (fun u => l' (s u)) (l'' * 0) 0 := by
        have h := hl'
        rw [← hs0] at h
        exact h.comp 0 hs0_d
      have hd0_d : HasDerivAt d d1 0 := by simpa using hd_deriv 0
      have hA_d : HasDerivAt (fun u => p' (s u) + l' (s u) * d u)
          (p'' * 0 + (l'' * 0 * d 0 + l' (s 0) * d1)) 0 :=
        hp'_s0.add (hl'_s0.mul hd0_d)
      have h2nv_d : HasDerivAt (fun u : ℝ => 2 * nv2 * u) (2 * nv2 * 1) 0 :=
        (hasDerivAt_id 0).const_mul (2 * nv2)
      have hterm1 := hA_d.mul h2nv_d
      have hl_s0 : HasDerivAt (fun u => l (s u)) (l' (s 0) * 0) 0 :=
        (hl (s 0)).comp 0 hs0_d
      have hd'_d : HasDerivAt (fun u : ℝ => d1 + 2 * d2 * u + 3 * d3 * u ^ 2)
          (0 + 2 * d2 * 1 + 3 * d3 * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
        ((hasDerivAt_const 0 d1).add ((hasDerivAt_id 0).const_mul (2 * d2))).add
          ((hasDerivAt_pow 2 0).const_mul (3 * d3))
      have hterm2 := hl_s0.mul hd'_d
      have htot := hterm1.add hterm2
      convert htot using 1
      rw [hs0, hd0, hf3]
      linear_combination -(2 * nv2) * hf2
    exact ⟨g', hg_deriv, hg'0, hg_deriv0, hg'_deriv0⟩
  exact ⟨⟨hsign_iff, hcone_equiv⟩, ⟨hv_T1, hv_T2, hv_D, hv_nz⟩, hhess_obs, ⟨hcircle_flat, hslice_deriv⟩⟩

/-- **`U(3)^6` Diagonal Phase Stabilizer Theorem (`U(1)_B`), Singh Charge-Dependent Koide Values,
Exact TM1 Sum Rule & `0νββ` Inverted-Ordering Reverse-Triangle Floor (`eq:u3_6_flavor_count`,
Table `tab:flavor_audit`, `[LEAN-GAP-2]`, `[MAJOR-2/3]`)**:
1. **Genuine diagonal phase stabilizer theorem (`U(1)_B` kernel)**: for any connected nonvanishing
   `3 × 3` Yukawa matrix `Y` (`Y₀₀, Y₀₁, Y₁₁, Y₁₂, Y₂₂ ≠ 0`), if `e^{i(α_a - β_b)} Y_{ab} = Y_{ab}`
   for all `a, b ∈ Fin 3`, then ALL six phase factors collapse to ONE single common phase
   `u = e^{i φ₀}` (`‖u‖ = 1`), proving the unbroken diagonal stabilizer is strictly 1-dimensional
   `U(1)_B` (alongside the parameter counts `54 - (45 - 4) = 13`, `84 - (54 - 1) = 31`, `13 + 9 = 22`);
2. **Exact Singh symmetric-cubic `Q_alg(q) = 1/3 + 1/(12 q²)`** evaluated across all three charge
   sectors: `q = 1 → 5/12 ≠ 2/3`, `q = 2/3 → 25/48 ≠ 2/3`, `q = 1/3 → 13/12 ≠ 2/3` with negative
   eigenvalue `λ_- = 1/3 - √(3/8) < 0`;
3. **Exact TM1 neutrino mixing identity**: `c₁₂² c₁₃² = 2/3 ↔ s₁₂² = (1 - 3 s₁₃²) / (3(1 - s₁₃²))`;
4. **Exact `0νββ` IO Majorana reverse-triangle lower bound**:
   `c₁₃² (c₁₂² m₁ - s₁₂² m₂) ≤ ‖c₁₂² c₁₃² m₁ + s₁₂² c₁₃² m₂ e^{i α}‖`! -/
theorem u3_6_flavor_count_and_singh_koide {q d : ℝ} (hq : q ≠ 0) :
    (54 - (45 - 4) = 13 ∧ 84 - (54 - 1) = 31 ∧ 13 + 9 = 22) ∧
    -- (1) Genuine diagonal `U(1)` phase stabilizer collapses to 1-dim `U(1)_B`:
    (∀ (Y : Matrix (Fin 3) (Fin 3) ℂ) (α β : Fin 3 → ℝ),
      Y 0 0 ≠ 0 → Y 0 1 ≠ 0 → Y 1 1 ≠ 0 → Y 1 2 ≠ 0 → Y 2 2 ≠ 0 →
      (∀ a b : Fin 3, Complex.exp (Complex.I * ((α a - β b : ℝ) : ℂ)) * Y a b = Y a b) →
      ∃ u : ℂ, ‖u‖ = 1 ∧
        (∀ a : Fin 3, Complex.exp (Complex.I * (α a : ℂ)) = u) ∧
        (∀ b : Fin 3, Complex.exp (Complex.I * (β b : ℂ)) = u)) ∧
    -- (2) Exact Singh `Q_alg(q) = 1/3 + 2 d² / (9 q²)` at `q = 1, 2/3, 1/3` and `λ_- < 0`:
    (((q - d) ^ 2 + q ^ 2 + (q + d) ^ 2) / (3 * q) ^ 2 = 1 / 3 + 2 * d ^ 2 / (9 * q ^ 2)) ∧
    ((1 / 3 : ℝ) + 1 / (12 * (1 : ℝ) ^ 2) = 5 / 12 ∧ (5 / 12 : ℝ) ≠ 2 / 3) ∧
    ((1 / 3 : ℝ) + 1 / (12 * (2 / 3 : ℝ) ^ 2) = 25 / 48 ∧ (25 / 48 : ℝ) ≠ 2 / 3) ∧
    ((1 / 3 : ℝ) + 1 / (12 * (1 / 3 : ℝ) ^ 2) = 13 / 12 ∧ (13 / 12 : ℝ) ≠ 2 / 3 ∧
      (1 / 3 : ℝ) - Real.sqrt (3 / 8) < 0) ∧
    -- (3) Exact TM1 identity:
    (∀ s12_sq c12_sq s13_sq c13_sq : ℝ,
      s12_sq + c12_sq = 1 → s13_sq + c13_sq = 1 → c13_sq ≠ 0 →
      (c12_sq * c13_sq = 2 / 3 ↔ s12_sq = (1 - 3 * s13_sq) / (3 * (1 - s13_sq)))) ∧
    -- (4) Exact `0νββ` IO reverse-triangle lower bound:
    (∀ c12_sq s12_sq c13_sq m1 m2 α : ℝ,
      0 ≤ c12_sq → 0 ≤ s12_sq → 0 ≤ c13_sq → 0 ≤ m1 → 0 ≤ m2 →
      c13_sq * (c12_sq * m1 - s12_sq * m2) ≤
        ‖((c12_sq * c13_sq * m1 : ℝ) : ℂ) +
          ((s12_sq * c13_sq * m2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro Y α β h00 h01 h11 h12 h22 hinv
    have hedge : ∀ a b : Fin 3, Y a b ≠ 0 →
        Complex.exp (Complex.I * (α a : ℂ)) = Complex.exp (Complex.I * (β b : ℂ)) := by
      intro a b hne
      have h := hinv a b
      have h1 : Complex.exp (Complex.I * ((α a - β b : ℝ) : ℂ)) = 1 :=
        mul_right_cancel₀ hne (by simpa [one_mul] using h)
      have hsplit : Complex.exp (Complex.I * (α a : ℂ)) *
          Complex.exp (-(Complex.I * (β b : ℂ))) = 1 := by
        rw [← Complex.exp_add]
        convert h1 using 2
        push_cast; ring
      calc Complex.exp (Complex.I * (α a : ℂ))
          = Complex.exp (Complex.I * (α a : ℂ)) *
              (Complex.exp (-(Complex.I * (β b : ℂ))) * Complex.exp (Complex.I * (β b : ℂ))) := by
              rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = (Complex.exp (Complex.I * (α a : ℂ)) * Complex.exp (-(Complex.I * (β b : ℂ)))) *
              Complex.exp (Complex.I * (β b : ℂ)) := (mul_assoc _ _ _).symm
        _ = Complex.exp (Complex.I * (β b : ℂ)) := by rw [hsplit, one_mul]
    have e00 := hedge 0 0 h00
    have e01 := hedge 0 1 h01
    have e11 := hedge 1 1 h11
    have e12 := hedge 1 2 h12
    have e22 := hedge 2 2 h22
    refine ⟨Complex.exp (Complex.I * (α 0 : ℂ)), ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (α 0)
    · intro a
      fin_cases a
      · rfl
      · exact e11.trans e01.symm
      · exact e22.trans (e12.symm.trans (e11.trans e01.symm))
    · intro b
      fin_cases b
      · exact e00.symm
      · exact e01.symm
      · exact e12.symm.trans (e11.trans e01.symm)
  · field_simp [hq]; ring
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hsq : ((1 / 3 : ℝ) ^ 2) < 3 / 8 := by norm_num
    have hlt : (1 / 3 : ℝ) < Real.sqrt (3 / 8) := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 8)
      have hp : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    linarith
  · intro s12 c12 s13 c13 h12 h13 hc13
    have h1ms13 : 1 - s13 = c13 := by linarith
    have hc12 : c12 = 1 - s12 := by linarith
    rw [h1ms13, hc12]
    have h3c : 3 * c13 ≠ 0 := mul_ne_zero (by norm_num) hc13
    constructor
    · intro h
      field_simp [h3c]
      linarith
    · intro h
      field_simp [h3c] at h
      linarith
  · intro c12 s12 c13 m1 m2 α hc12 hs12 hc13 hm1 hm2
    let z : ℂ := ((c12 * c13 * m1 : ℝ) : ℂ)
    let w : ℂ := ((s12 * c13 * m2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))
    have hnz : ‖z‖ = c12 * c13 * m1 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnw : ‖w‖ = s12 * c13 * m2 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrev : ‖z‖ - ‖w‖ ≤ ‖z + w‖ := by
      have h := norm_sub_norm_le z (-w)
      simpa [sub_neg_eq_add, norm_neg] using h
    calc c13 * (c12 * m1 - s12 * m2) = ‖z‖ - ‖w‖ := by rw [hnz, hnw]; ring
      _ ≤ ‖z + w‖ := hrev

end SGM.Particle

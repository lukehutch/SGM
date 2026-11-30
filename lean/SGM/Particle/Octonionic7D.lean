import SGM.Algebra.BimoduleOctonions
import SGM.Particle.SevenFrontiers
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Temporal 3+1D Quaternionic Dynamics vs. Atemporal 7D Octonionic Internal Substrate
(Paper V V3.1: `papers/sgm_particle.tex` Subsection VII.H `sec:7d_octonionic_substrate` —
`thm:cross_temporal_dichotomy`, `thm:g2_stabilizer_chain`, `thm:7d_foundations_audit`)

Formalizes all six core algebraic, non-associative, Lie-algebraic, and quantum-foundational
theorems of Paper V V3.1 directly on Paper II's canonical Fano octonions `SGM.Algebra.Oct`
(triples `(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)`) and Albert's `J3Oct`:
1. **`oct_7d_baccab_jacobi_and_malcev` (`thm:cross_temporal_dichotomy`(1)–(2))**:
   Full 21-variable symbolic proof on `Im(𝕆)` of orthogonality, `|u ×₇ v|² = |u|²|v|² - ⟨u,v⟩²`,
   the 7D modified BAC–CAB identity `u ×₇ (v ×₇ w) = ⟨u,w⟩ v - ⟨u,v⟩ w - (1/2) [u,v,w]`,
   the Jacobi–associator identity `J₇(u,v,w) = -(3/2) [u,v,w]`, the exact 21-variable 7D Malcev
   identity `J₇(u, v, u ×₇ w) = J₇(u, v, w) ×₇ u`, and exact 3D quaternionic specialization
   (`[u,v,w] = 0`, Lagrange BAC–CAB, `J₃ = 0`).
2. **`oct_k3_trotter_moufang_defect` (`thm:cross_temporal_dichotomy`(3))**:
   Exact non-perturbative `k = 3` exponential associator
   `Oct.assoc (octExpIm θ₁ u) (octExpIm θ₂ v) (octExpIm θ₃ w) = (sin θ₁ sin θ₂ sin θ₃) • [u,v,w]`,
   attaining `+(2 sin θ₁ sin θ₂ sin θ₃) • e₇` on `(e₁, e₂, e₄)`, with associative control `0` on
   `(e₁, e₂, e₃)` and exact Artin `k = 2` associativity on `(u, v, u)`.
3. **`oct_transverse_associator_eq_commutator` (`thm:7d_foundations_audit`(3))**:
   Full 12-variable transverse associator identity `[a, b, w] = (a*b - b*a) * w` for all
   `a, b ∈ ℍ₀` and `w ∈ ℍ₀⊥`, vanishing for `w ≠ 0` if and only if `a * b = b * a`.
4. **`oct_bell_product_and_tsirelson_gram` (`thm:7d_foundations_audit`(1)–(2))**:
   16-variable Hurwitz norm multiplicativity `|x*y|² = |x|²|y|²`, 13-variable octonionic Bell
   product `Re[(a*Λ)*(Λ*b)] = |Λ|² ⟨a, b⟩ = ⟨conj(a*Λ), Λ*b⟩_{ℝ⁸}` and exact imaginary
   decomposition `Im[(a*Λ)*(Λ*b)] = (|Λ₄|² - |Λ₃|²)(a ×₇ b) + 2 ((a ×₇ b) Λ₃) Λ₄`, plus the
   exact real-Gram Tsirelson CHSH bound `|⟨u₀,v₀⟩ + ⟨u₀,v₁⟩ + ⟨u₁,v₀⟩ - ⟨u₁,v₁⟩| ≤ 2√2`.
5. **`gisin_signaling_and_j3o_peirce_sorkin` (`thm:7d_foundations_audit`(1),(3))**:
   Exact Gisin `E_{6(-26)}` boost signaling bias `1/(1 + exp(-4λ)) - 1/2 = (1/2) tanh(2λ)`
   (vanishing iff `λ = 0`, equaling `7/18` at `λ = (3/4) ln 2`), and exact 27-variable Sorkin
   third-order interference vanishing `I₃(X) = 0` on Albert's `J₃(𝕆)`.
6. **`g2_derivation_stabilizer_chain` (`thm:g2_stabilizer_chain`)**:
   Complete two-sided characterization of `g₂ = Der(𝕆)` on Paper II's Fano triples:
   - `IsOctDeriv D ↔ ∃! p : Fin 14 → ℝ, D = g2Param p` (exact `dim g₂ = 14`);
   - `Stab_{g₂}(e₇) ↔ ∃! p : Fin 8 → ℝ, D = su3Param p` (`dim = 8`), EVERY element commuting
     with `J_{e₇}` and having `tr(D) = tr(J_{e₇} D) = 0` (`su(3)`);
   - `Stab_{g₂}(ℍ₀) ↔ ∃! (a, b) : (Fin 3 → ℝ) × (Fin 3 → ℝ), D = su2IntParam a + su2DiagParam b`
     (`dim = 6 = 3 + 3`), with `su(2)_int` trivial on `ℍ₀`, `[su(2)_int, su(2)_diag] = 0`, and
     exact `su(2)` Lie brackets on both 3D simple ideals;
   - `Stab_{g₂}(ℍ₀, e₇) ↔ ∃! c : Fin 3 → ℝ, D = so3Param c` (`dim = 3`), confirming the 11D
     homogeneous double-fibration dimensions `8 ← 11 → 6`.
-/

namespace SGM.Particle

open SGM.Algebra

/-! ### Part 0: Compact Module-Level Octonion Helpers (Avoiding 3-Octonion Component Blowup) -/

/-- Pure-imaginary projection `Im(x) = (0, c₁, …, c₇)` on `Oct`. -/
def octIm (x : Oct) : Oct := ⟨0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7⟩

/-- 7D octonionic vector cross product `u ×₇ v = Im(u * v)` on `Im(𝕆)`. -/
def octCross7 (u v : Oct) : Oct := octIm (u * v)

/-- 7D Jacobiator `J₇(u, v, w) = u ×₇ (v ×₇ w) + v ×₇ (w ×₇ u) + w ×₇ (u ×₇ v)`. -/
def octJacobi7 (u v w : Oct) : Oct :=
  octCross7 u (octCross7 v w) + octCross7 v (octCross7 w u) + octCross7 w (octCross7 u v)

/-- Octonionic exponential `exp(θ u) = cos θ · 1 + sin θ · u` along a unit imaginary axis `u`. -/
noncomputable def octExpIm (θ : ℝ) (u : Oct) : Oct :=
  Real.cos θ • (1 : Oct) + Real.sin θ • u

/-- Quadratic representation `U_P(X) = 2 (P ∘ (P ∘ X)) - P² ∘ X` on Albert's `J₃(𝕆)`. -/
noncomputable def jQuadRep (P X : J3Oct) : J3Oct :=
  (2 : ℝ) • J3Oct.jMul P (J3Oct.jMul P X) - J3Oct.jMul (J3Oct.jSq P) X

private lemma o_conj_conj (x : Oct) : octConj (octConj x) = x := by ext <;> simp
private lemma o_conj_add (x y : Oct) : octConj (x + y) = octConj x + octConj y := by ext <;> simp <;> ring
private lemma o_conj_smul (r : ℝ) (x : Oct) : octConj (r • x) = r • octConj x := by ext <;> simp
private lemma o_conj_mul (x y : Oct) : octConj (x * y) = octConj y * octConj x := by ext <;> simp <;> ring
private lemma o_mul_add (x y z : Oct) : x * (y + z) = x * y + x * z := by ext <;> simp <;> ring
private lemma o_add_mul (x y z : Oct) : (x + y) * z = x * z + y * z := by ext <;> simp <;> ring
private lemma o_sub_mul (x y z : Oct) : (x - y) * z = x * z - y * z := by ext <;> simp <;> ring
private lemma o_mul_sub (x y z : Oct) : x * (y - z) = x * y - x * z := by ext <;> simp <;> ring
private lemma o_smul_mul (r : ℝ) (x y : Oct) : (r • x) * y = r • (x * y) := by ext <;> simp <;> ring
private lemma o_mul_smul (r : ℝ) (x y : Oct) : x * (r • y) = r • (x * y) := by ext <;> simp <;> ring
private lemma o_neg_mul (x y : Oct) : (-x) * y = -(x * y) := by ext <;> simp <;> ring
private lemma o_mul_neg (x y : Oct) : x * (-y) = -(x * y) := by ext <;> simp <;> ring
private lemma o_mul_one (x : Oct) : x * (1 : Oct) = x := by ext <;> simp
private lemma o_one_mul (x : Oct) : (1 : Oct) * x = x := by ext <;> simp
private lemma o_dot_comm (x y : Oct) : octDot x y = octDot y x := by unfold octDot; ring
private lemma o_dot_self (x : Oct) : octDot x x = Oct.normSq x := by unfold octDot Oct.normSq; ring
private lemma o_dot_conj_conj (x y : Oct) : octDot (octConj x) (octConj y) = octDot x y := by
  unfold octDot octConj; simp
private lemma o_dot_conj_left (x y : Oct) : octDot (octConj x) y = (x * y).c0 := by
  unfold octDot octConj; simp; ring
private lemma o_dot_add_left (x y z : Oct) : octDot (x + y) z = octDot x z + octDot y z := by
  unfold octDot; simp; ring
private lemma o_dot_add_right (x y z : Oct) : octDot x (y + z) = octDot x y + octDot x z := by
  unfold octDot; simp; ring
private lemma o_dot_smul_left (r : ℝ) (x y : Oct) : octDot (r • x) y = r * octDot x y := by
  unfold octDot; simp; ring
private lemma o_dot_smul_right (r : ℝ) (x y : Oct) : octDot x (r • y) = r * octDot x y := by
  unfold octDot; simp; ring
private lemma oct_eq_zero_of_normSq_eq_zero {x : Oct} (hx : Oct.normSq x = 0) : x = 0 := by
  have hsq : x.c0 ^ 2 + x.c1 ^ 2 + x.c2 ^ 2 + x.c3 ^ 2 +
      x.c4 ^ 2 + x.c5 ^ 2 + x.c6 ^ 2 + x.c7 ^ 2 = 0 := hx
  have h0 : x.c0 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h1 : x.c1 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h2 : x.c2 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h3 : x.c3 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h4 : x.c4 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h5 : x.c5 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h6 : x.c6 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  have h7 : x.c7 ^ 2 = 0 := by
    nlinarith [sq_nonneg x.c0, sq_nonneg x.c1, sq_nonneg x.c2, sq_nonneg x.c3,
      sq_nonneg x.c4, sq_nonneg x.c5, sq_nonneg x.c6, sq_nonneg x.c7]
  ext
  · exact sq_eq_zero_iff.mp h0
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp h2
  · exact sq_eq_zero_iff.mp h3
  · exact sq_eq_zero_iff.mp h4
  · exact sq_eq_zero_iff.mp h5
  · exact sq_eq_zero_iff.mp h6
  · exact sq_eq_zero_iff.mp h7
private lemma o_re_mul_comm (x y : Oct) : (x * y).c0 = (y * x).c0 := by simp only [Oct.mul_c0]; ring
private lemma o_re_mul_assoc (x y z : Oct) : ((x * y) * z).c0 = (x * (y * z)).c0 := by
  simp only [Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3,
    Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring

private lemma o_conj_mul_left (x y : Oct) : octConj x * (x * y) = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring
private lemma o_mul_conj_left (x y : Oct) : x * (octConj x * y) = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring
private lemma o_conj_mul_right (x y : Oct) : (y * octConj x) * x = Oct.normSq x • y := by
  ext <;> simp [Oct.normSq] <;> ring

private lemma o_conj_mul_self (x : Oct) : octConj x * x = Oct.normSq x • (1 : Oct) := by
  simpa [o_mul_one] using o_conj_mul_left x 1
private lemma o_mul_conj_self (x : Oct) : x * octConj x = Oct.normSq x • (1 : Oct) := by
  simpa [o_mul_one] using o_mul_conj_left x 1

private lemma o_pol_left (x y z : Oct) :
    x * (octConj y * z) + y * (octConj x * z) = (2 * octDot x y) • z := by
  have hxy := o_mul_conj_left (x + y) z
  have hx := o_mul_conj_left x z
  have hy := o_mul_conj_left y z
  have hnorm : Oct.normSq (x + y) = Oct.normSq x + Oct.normSq y + 2 * octDot x y := by
    simp only [Oct.normSq, octDot, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
      Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7]; ring
  rw [o_conj_add, o_add_mul, o_add_mul, o_mul_add, o_mul_add, hnorm, hx, hy] at hxy
  have hgoal : x * (octConj y * z) + y * (octConj x * z) =
      ((Oct.normSq x • z + x * (octConj y * z)) + (y * (octConj x * z) + Oct.normSq y • z)) -
      (Oct.normSq x • z + Oct.normSq y • z) := by module
  rw [hgoal, hxy]; module

private lemma o_pol_right (x y z : Oct) :
    (z * octConj y) * x + (z * octConj x) * y = (2 * octDot x y) • z := by
  have h := congr_arg octConj (o_pol_left (octConj x) (octConj y) (octConj z))
  simp only [o_conj_add, o_conj_mul, o_conj_conj, o_conj_smul, o_dot_conj_conj] at h
  exact h

private lemma o_sandwich_sq (x y : Oct) :
    x * (y * x) = (2 * octDot (octConj y) x) • x - Oct.normSq x • octConj y := by
  have h := o_pol_left x (octConj y) x
  rw [o_conj_conj, o_dot_comm, o_conj_mul_self, o_mul_smul, o_mul_one] at h
  have hsub : x * (y * x) =
      (x * (y * x) + Oct.normSq x • octConj y) - Oct.normSq x • octConj y := by module
  rw [hsub, h]

private lemma o_flex (x y : Oct) : (x * y) * x = x * (y * x) := by
  have h := o_pol_right x (octConj y) x
  rw [o_conj_conj, o_dot_comm, o_mul_conj_self, o_smul_mul, o_one_mul] at h
  have hsub : (x * y) * x =
      ((x * y) * x + Oct.normSq x • octConj y) - Oct.normSq x • octConj y := by module
  rw [hsub, h, ← o_sandwich_sq]

private lemma o_moufang_mid (x y z : Oct) : (x * y) * (z * x) = x * ((y * z) * x) := by
  have h := o_pol_left (x * y) (octConj z) x
  have h1 : octConj (x * y) * x = Oct.normSq x • octConj y := by
    rw [o_conj_mul, o_conj_mul_right]
  have h2 : octDot (x * y) (octConj z) = octDot (octConj (y * z)) x := by
    rw [o_dot_comm, o_dot_conj_left, o_dot_conj_left, ← o_re_mul_assoc,
        o_re_mul_comm, ← o_re_mul_assoc]
  rw [o_conj_conj, h1, o_mul_smul, ← o_conj_mul y z, h2] at h
  have hsub : (x * y) * (z * x) =
      ((x * y) * (z * x) + Oct.normSq x • octConj (y * z)) - Oct.normSq x • octConj (y * z) := by
    module
  rw [hsub, h, ← o_sandwich_sq]

private lemma o_moufang_left (x y z : Oct) : x * (y * (x * z)) = ((x * y) * x) * z := by
  have h := o_pol_left x (octConj y) (x * z)
  rw [o_conj_conj, o_conj_mul_left, o_mul_smul, o_dot_comm] at h
  have hsub : x * (y * (x * z)) =
      (x * (y * (x * z)) + Oct.normSq x • (octConj y * z)) - Oct.normSq x • (octConj y * z) := by
    module
  rw [hsub, h, o_flex, o_sandwich_sq, o_sub_mul, o_smul_mul, o_smul_mul]

/-- Hurwitz 16-variable norm multiplicativity `|x * y|² = |x|² |y|²` on `𝕆`. -/
private lemma o_normSq_mul (x y : Oct) : Oct.normSq (x * y) = Oct.normSq x * Oct.normSq y := by
  have h1 : Oct.normSq (x * y) = (octConj (x * y) * (x * y)).c0 := by
    rw [← o_dot_conj_left, o_conj_conj, o_dot_self]
  rw [h1, o_conj_mul, o_re_mul_assoc, o_conj_mul_left, o_mul_smul, Oct.smul_c0]
  have h2 : (octConj y * y).c0 = Oct.normSq y := by
    rw [← o_dot_conj_left, o_conj_conj, o_dot_self]
  rw [h2]

private lemma o_conj_of_im {u : Oct} (hu : u.c0 = 0) : octConj u = -u := by
  ext <;> simp [octConj, hu]

private lemma o_im_eq_sub (x : Oct) : octIm x = x - x.c0 • (1 : Oct) := by
  ext <;> simp [octIm]

private lemma o_im_mul_c0 {u v : Oct} (hu : u.c0 = 0) (hv : v.c0 = 0) :
    (u * v).c0 = -octDot u v := by
  simp only [Oct.mul_c0, octDot, hu, hv]; ring

private lemma o_im_anticomm {u v : Oct} (hu : u.c0 = 0) (hv : v.c0 = 0) :
    u * v + v * u = (-(2 * octDot u v)) • (1 : Oct) := by
  ext <;> simp [octDot, hu, hv] <;> ring

private lemma o_cross_eq_mul_add {u v : Oct} (hu : u.c0 = 0) (hv : v.c0 = 0) :
    octCross7 u v = u * v + octDot u v • (1 : Oct) := by
  rw [octCross7, o_im_eq_sub, o_im_mul_c0 hu hv]; module

private lemma o_assoc_c0 (x y z : Oct) : (Oct.assoc x y z).c0 = 0 := by
  simp only [Oct.assoc, Oct.sub_c0, o_re_mul_assoc, sub_self]

private lemma o_assoc_alt_12 (x y z : Oct) : Oct.assoc x y z = -Oct.assoc y x z := by
  have hsq : ∀ a : Oct, (a * a) * z = a * (a * z) := by
    intro a
    have h1 : a + octConj a = (2 * a.c0) • (1 : Oct) := by ext <;> simp; ring
    have ha : octConj a = (2 * a.c0) • (1 : Oct) - a := eq_sub_of_add_eq' h1
    have hL := o_mul_conj_left a z
    have hR := o_mul_conj_self a
    rw [ha, o_sub_mul, o_smul_mul, o_one_mul, o_mul_sub, o_mul_smul] at hL
    rw [ha, o_mul_sub, o_mul_smul, o_mul_one] at hR
    have hRz := congr_arg (· * z) hR
    rw [o_sub_mul, o_smul_mul, o_smul_mul, o_one_mul] at hRz
    have hsub : (a * a) * z - a * (a * z) =
        (((2 * a.c0) • (a * z) - a * (a * z)) - ((2 * a.c0) • (a * z) - (a * a) * z)) := by module
    apply sub_eq_zero.mp
    rw [hsub, hL, hRz, sub_self]
  have hxy := hsq (x + y)
  have hx := hsq x
  have hy := hsq y
  simp only [o_add_mul, o_mul_add] at hxy
  have h0 : Oct.assoc x y z + Oct.assoc y x z =
      (((x * x) * z + (y * x) * z + ((x * y) * z + (y * y) * z)) -
       (x * (x * z) + y * (x * z) + (x * (y * z) + y * (y * z)))) -
      (((x * x) * z - x * (x * z)) + ((y * y) * z - y * (y * z))) := by
    simp only [Oct.assoc]; module
  have hsum : Oct.assoc x y z + Oct.assoc y x z = 0 := by
    rw [h0, hxy, hx, hy, sub_self, sub_self, sub_self, add_zero, sub_zero]
  exact eq_neg_of_add_eq_zero_left hsum

private lemma o_assoc_alt_23 (x y z : Oct) : Oct.assoc x y z = -Oct.assoc x z y := by
  have h := congr_arg octConj (o_assoc_alt_12 (octConj z) (octConj y) (octConj x))
  have hc : ∀ a b c : Oct, octConj (Oct.assoc a b c) = -Oct.assoc (octConj c) (octConj b) (octConj a) := by
    intro a b c
    simp only [Oct.assoc]
    have hsub : octConj ((a * b) * c - a * (b * c)) = octConj ((a * b) * c) - octConj (a * (b * c)) := by
      ext <;> simp <;> ring
    rw [hsub, o_conj_mul, o_conj_mul, o_conj_mul, o_conj_mul]; module
  rw [hc, o_conj_conj, o_conj_conj, o_conj_conj] at h
  have hneg : octConj (-Oct.assoc (octConj y) (octConj z) (octConj x)) =
      -octConj (Oct.assoc (octConj y) (octConj z) (octConj x)) := by ext <;> simp
  rw [hneg, hc, o_conj_conj, o_conj_conj, o_conj_conj, neg_neg] at h
  have := congr_arg Neg.neg h
  simpa using this

private lemma o_assoc_cyc (x y z : Oct) : Oct.assoc y z x = Oct.assoc x y z := by
  rw [o_assoc_alt_23 y z x, o_assoc_alt_12 y x z, neg_neg]

/-! ### Part 1: 7D Modified BAC–CAB, Jacobi–Associator & Malcev Identity (`thm:cross_temporal_dichotomy`(1)–(2)) -/

/-- **21-Variable 7D Cross-Product Orthogonality, Modified BAC–CAB, Jacobi–Associator, Exact Malcev
Identity & 3D Quaternionic Control (`thm:cross_temporal_dichotomy`(1)–(2))**:
For ALL pure-imaginary octonions `u, v, w ∈ Im(𝕆)` (`c₀ = 0`):
1. `⟨u ×₇ v, u⟩ = 0`, `⟨u ×₇ v, v⟩ = 0`, and `|u ×₇ v|² = |u|² |v|² - ⟨u, v⟩²`;
2. **7D modified BAC–CAB:** `u ×₇ (v ×₇ w) = ⟨u, w⟩ v - ⟨u, v⟩ w - (1/2) [u, v, w]`;
3. **7D Jacobi–associator:** `J₇(u, v, w) = -(3/2) [u, v, w]`;
4. **Exact 21-variable 7D Malcev identity:** `J₇(u, v, u ×₇ w) = J₇(u, v, w) ×₇ u`;
5. **3D quaternionic (`Im(ℍ₀)`) specialization:** `[u, v, w] = 0`, Lagrange BAC–CAB, and `J₇ = 0`! -/
theorem oct_7d_baccab_jacobi_and_malcev
    (u v w : Oct) (hu : u.c0 = 0) (hv : v.c0 = 0) (hw : w.c0 = 0) :
    (octDot (octCross7 u v) u = 0 ∧ octDot (octCross7 u v) v = 0 ∧
      Oct.normSq (octCross7 u v) = Oct.normSq u * Oct.normSq v - (octDot u v) ^ 2) ∧
    (octCross7 u (octCross7 v w) =
      octDot u w • v - octDot u v • w - (1 / 2 : ℝ) • Oct.assoc u v w) ∧
    (octJacobi7 u v w = (-(3 / 2 : ℝ)) • Oct.assoc u v w) ∧
    (octJacobi7 u v (octCross7 u w) = octCross7 (octJacobi7 u v w) u) ∧
    ((u.c4 = 0 ∧ u.c5 = 0 ∧ u.c6 = 0 ∧ u.c7 = 0) →
     (v.c4 = 0 ∧ v.c5 = 0 ∧ v.c6 = 0 ∧ v.c7 = 0) →
     (w.c4 = 0 ∧ w.c5 = 0 ∧ w.c6 = 0 ∧ w.c7 = 0) →
     Oct.assoc u v w = 0 ∧
     octCross7 u (octCross7 v w) = octDot u w • v - octDot u v • w ∧
     octJacobi7 u v w = 0) := by
  have h1 : octDot (octCross7 u v) u = 0 ∧ octDot (octCross7 u v) v = 0 ∧
      Oct.normSq (octCross7 u v) = Oct.normSq u * Oct.normSq v - (octDot u v) ^ 2 := by
    have hnorm := o_normSq_mul u v
    have hc0 := o_im_mul_c0 hu hv
    have hn_eq : Oct.normSq (octCross7 u v) = Oct.normSq (u * v) - ((u * v).c0) ^ 2 := by
      simp only [octCross7, octIm, Oct.normSq]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [octCross7, octIm, octDot]; simp [hu, hv]; ring
    · simp only [octCross7, octIm, octDot]; simp [hu, hv]; ring
    · rw [hn_eq, hnorm, hc0]; ring
  have hbaccab : ∀ a b c : Oct, a.c0 = 0 → b.c0 = 0 → c.c0 = 0 →
      octCross7 a (octCross7 b c) =
        octDot a c • b - octDot a b • c - (1 / 2 : ℝ) • Oct.assoc a b c := by
    intro a b c ha hb hc
    have hca : octConj a = -a := o_conj_of_im ha
    have hcb : octConj b = -b := o_conj_of_im hb
    have hcc : octConj c = -c := o_conj_of_im hc
    have h1' : (a * b) * c + (a * c) * b = (-(2 * octDot b c)) • a := by
      have hp := o_pol_right c b a
      rw [hcb, hcc, o_mul_neg, o_neg_mul, o_mul_neg, o_neg_mul, o_dot_comm] at hp
      have := congr_arg Neg.neg hp
      simpa [neg_add, smul_neg, add_comm] using this
    have h2' : a * (b * c) + b * (a * c) = (-(2 * octDot a b)) • c := by
      have hp := o_pol_left a b c
      rw [hca, hcb, o_neg_mul, o_mul_neg, o_neg_mul, o_mul_neg] at hp
      have := congr_arg Neg.neg hp
      simpa [neg_add, smul_neg, add_comm] using this
    have hbc_im : (octCross7 b c).c0 = 0 := rfl
    have hac_im : (octCross7 a c).c0 = 0 := rfl
    have h3' : b * (a * c) + (a * c) * b =
        (-(2 * octDot a c)) • b - (2 * octDot b (octCross7 a c)) • (1 : Oct) := by
      have hac := o_cross_eq_mul_add ha hc
      have hmul : a * c = octCross7 a c - octDot a c • (1 : Oct) := by
        rw [hac]; module
      have hanti := o_im_anticomm hb hac_im
      rw [hmul, o_mul_sub, o_sub_mul, o_mul_smul, o_smul_mul, o_mul_one, o_one_mul]
      have hrearr : (b * octCross7 a c - octDot a c • b) + (octCross7 a c * b - octDot a c • b) =
          (b * octCross7 a c + octCross7 a c * b) - (2 * octDot a c) • b := by module
      rw [hrearr, hanti]; module
    have hdot_im : ∀ x y : Oct, x.c0 = 0 → octDot x (octIm y) = -(x * y).c0 := by
      intro x y hx; simp only [octDot, octIm, Oct.mul_c0, hx]; ring
    have hdot_eq : octDot b (octCross7 a c) = -octDot a (octCross7 b c) := by
      have hL : octDot b (octCross7 a c) = -((b * (a * c)).c0) := hdot_im b (a * c) hb
      have hR : octDot a (octCross7 b c) = -((a * (b * c)).c0) := hdot_im a (b * c) ha
      have hbac : (b * (a * c)).c0 = -((a * (b * c)).c0) := by
        have := congr_arg Oct.c0 h2'
        simp only [Oct.add_c0, Oct.smul_c0, hc, mul_zero] at this
        linarith
      rw [hL, hR, hbac, neg_neg]
    have hsum : (a * b) * c + a * (b * c) =
        (2 * octDot a c) • b - (2 * octDot a b) • c - (2 * octDot b c) • a -
          (2 * octDot a (octCross7 b c)) • (1 : Oct) := by
      have hcomb : (a * b) * c + a * (b * c) =
          (((a * b) * c + (a * c) * b) + (a * (b * c) + b * (a * c))) -
            (b * (a * c) + (a * c) * b) := by module
      rw [hcomb, h1', h2', h3', hdot_eq]; module
    have hdiff : a * (b * c) = (1 / 2 : ℝ) • (((a * b) * c + a * (b * c)) - Oct.assoc a b c) := by
      simp only [Oct.assoc]; module
    rw [o_cross_eq_mul_add ha hbc_im]
    have hmul_bc : a * octCross7 b c = a * (b * c) + octDot b c • a := by
      rw [o_cross_eq_mul_add hb hc, o_mul_add, o_mul_smul, o_mul_one]
    rw [hmul_bc, hdiff, hsum]; module
  have hjac : ∀ a b c : Oct, a.c0 = 0 → b.c0 = 0 → c.c0 = 0 →
      octJacobi7 a b c = (-(3 / 2 : ℝ)) • Oct.assoc a b c := by
    intro a b c ha hb hc
    unfold octJacobi7
    rw [hbaccab a b c ha hb hc, hbaccab b c a hb hc ha, hbaccab c a b hc ha hb,
        o_assoc_cyc a b c, o_assoc_cyc b c a, o_assoc_cyc a b c,
        o_dot_comm b a, o_dot_comm c b, o_dot_comm c a]
    module
  have hmalcev : octJacobi7 u v (octCross7 u w) = octCross7 (octJacobi7 u v w) u := by
    have huw_im : (octCross7 u w).c0 = 0 := rfl
    rw [hjac u v (octCross7 u w) hu hv huw_im, hjac u v w hu hv hw]
    have hassoc_im : (Oct.assoc u v w).c0 = 0 := o_assoc_c0 u v w
    have hsc : octCross7 ((-(3 / 2 : ℝ)) • Oct.assoc u v w) u =
        (-(3 / 2 : ℝ)) • octCross7 (Oct.assoc u v w) u := by
      simp only [octCross7, o_smul_mul]
      ext <;> simp [octIm]
    rw [hsc]
    congr 1
    have hL_eq : Oct.assoc u v (octCross7 u w) = Oct.assoc u v (u * w) := by
      rw [o_cross_eq_mul_add hu hw]
      simp only [Oct.assoc, o_mul_add, o_mul_smul, o_mul_one]
      module
    have hdot_u : octDot (Oct.assoc u v w) u = 0 := by
      have h0 : (Oct.assoc u v w * u).c0 = 0 := by
        simp only [Oct.assoc, o_sub_mul, Oct.sub_c0]
        rw [o_re_mul_assoc (u * v) w u, o_moufang_mid u v w, ← o_flex u (v * w), sub_self]
      have hdot := o_im_mul_c0 hassoc_im hu
      linarith
    have hR_eq : octCross7 (Oct.assoc u v w) u = Oct.assoc u v w * u := by
      rw [o_cross_eq_mul_add hassoc_im hu, hdot_u, zero_smul, add_zero]
    rw [hL_eq, hR_eq]
    have hcu : octConj u = -u := o_conj_of_im hu
    have hcw : octConj w = -w := o_conj_of_im hw
    have hterm1 : (u * v) * (u * w) = -u * ((v * w) * u) - (2 * octDot u w) • (u * v) := by
      have hanti := o_im_anticomm hu hw
      have huw : u * w = -(w * u) - (2 * octDot u w) • (1 : Oct) := by
        have := eq_sub_of_add_eq hanti
        rw [this]; module
      rw [huw, o_mul_sub, o_mul_neg, o_mul_smul, o_mul_one, o_moufang_mid u v w, o_neg_mul]
    have hterm2 : u * (v * (u * w)) = ((u * v) * u) * w := o_moufang_left u v w
    have hterm3 : ((u * v) * w) * u = -(2 * octDot u w) • (u * v) - ((u * v) * u) * w := by
      have hp := o_pol_right u w (u * v)
      rw [hcu, hcw, o_mul_neg, o_neg_mul, o_mul_neg, o_neg_mul] at hp
      have hp' : ((u * v) * w) * u + ((u * v) * u) * w = -(2 * octDot u w) • (u * v) := by
        have := congr_arg Neg.neg hp; simpa [neg_add, smul_neg, add_comm] using this
      exact eq_sub_of_add_eq hp'
    have hterm4 : (u * (v * w)) * u = u * ((v * w) * u) := o_flex u (v * w)
    simp only [Oct.assoc, o_sub_mul]
    rw [hterm1, hterm2, hterm3, hterm4, o_neg_mul]
    module
  refine ⟨h1, hbaccab u v w hu hv hw, hjac u v w hu hv hw, hmalcev, ?_⟩
  rintro ⟨hu4, hu5, hu6, hu7⟩ ⟨hv4, hv5, hv6, hv7⟩ ⟨hw4, hw5, hw6, hw7⟩
  have ha0 : Oct.assoc u v w = 0 := by
    ext <;> simp [Oct.assoc, hu, hv, hw, hu4, hu5, hu6, hu7, hv4, hv5, hv6, hv7, hw4, hw5, hw6, hw7] <;> ring
  refine ⟨ha0, ?_, ?_⟩
  · rw [hbaccab u v w hu hv hw, ha0, smul_zero, sub_zero]
  · rw [hjac u v w hu hv hw, ha0, smul_zero]

/-! ### Part 2: Non-Perturbative `k = 3` Trotter–Moufang Obstruction (`thm:cross_temporal_dichotomy`(3)) -/

/-- **Non-Perturbative `k = 3` Trotter–Moufang Obstruction & Artin `k = 2` Control
(`thm:cross_temporal_dichotomy`(3))**:
1. For ALL angles `θ₁, θ₂, θ₃ : ℝ` and ALL `u, v, w : Oct`:
   `[(exp(θ₁ u))(exp(θ₂ v))](exp(θ₃ w)) - (exp(θ₁ u))[(exp(θ₂ v))(exp(θ₃ w))] = (sin θ₁ sin θ₂ sin θ₃) • [u, v, w]`;
2. Evaluated on Paper II's non-associative triple `(e₁, e₂, e₄)`, the exact defect is
   `+(2 sin θ₁ sin θ₂ sin θ₃) • e₇`;
3. **Associative controls:** on the quaternionic Fano triple `(e₁, e₂, e₃)` the defect vanishes
   identically (`= 0`), and for any two axes `(u, v, u)` (Artin `k = 2`), the defect vanishes (`= 0`)! -/
theorem oct_k3_trotter_moufang_defect (θ₁ θ₂ θ₃ : ℝ) (u v w : Oct) :
    (Oct.assoc (octExpIm θ₁ u) (octExpIm θ₂ v) (octExpIm θ₃ w) =
      (Real.sin θ₁ * Real.sin θ₂ * Real.sin θ₃) • Oct.assoc u v w) ∧
    (Oct.assoc (octExpIm θ₁ Oct.oe1) (octExpIm θ₂ Oct.oe2) (octExpIm θ₃ Oct.oe4) =
      (2 * Real.sin θ₁ * Real.sin θ₂ * Real.sin θ₃) • Oct.oe7) ∧
    (Oct.assoc (octExpIm θ₁ Oct.oe1) (octExpIm θ₂ Oct.oe2) (octExpIm θ₃ Oct.oe3) = 0) ∧
    (Oct.assoc (octExpIm θ₁ u) (octExpIm θ₂ v) (octExpIm θ₃ u) = 0) := by
  have hgen : ∀ a b c : Oct,
      Oct.assoc (octExpIm θ₁ a) (octExpIm θ₂ b) (octExpIm θ₃ c) =
        (Real.sin θ₁ * Real.sin θ₂ * Real.sin θ₃) • Oct.assoc a b c := by
    intro a b c
    simp only [Oct.assoc, octExpIm, o_add_mul, o_mul_add, o_smul_mul, o_mul_smul, o_mul_one, o_one_mul]
    module
  have h124 : Oct.assoc Oct.oe1 Oct.oe2 Oct.oe4 = (2 : ℝ) • Oct.oe7 := by
    ext <;> simp [Oct.assoc, Oct.oe1, Oct.oe2, Oct.oe4, Oct.oe7]; norm_num
  have h123 : Oct.assoc Oct.oe1 Oct.oe2 Oct.oe3 = 0 := by
    ext <;> simp [Oct.assoc, Oct.oe1, Oct.oe2, Oct.oe3]
  have huvu : Oct.assoc u v u = 0 := by
    simp only [Oct.assoc, o_flex, sub_self]
  refine ⟨hgen u v w, ?_, ?_, ?_⟩
  · rw [hgen Oct.oe1 Oct.oe2 Oct.oe4, h124]; module
  · rw [hgen Oct.oe1 Oct.oe2 Oct.oe3, h123, smul_zero]
  · rw [hgen u v u, huvu, smul_zero]

/-! ### Part 3: Transverse Plaquette–Associator Identity (`thm:7d_foundations_audit`(3)) -/

/-- **12-Variable Transverse Associator–Commutator Identity (`thm:7d_foundations_audit`(3))**:
For ALL quaternionic observer elements `a, b ∈ ℍ₀` (`c₄ = c₅ = c₆ = c₇ = 0`) and ALL transverse
octonionic fiber components `w ∈ ℍ₀⊥` (`c₀ = c₁ = c₂ = c₃ = 0`):
1. Exact identity: `[a, b, w] = (a * b - b * a) * w`;
2. Sharp vanishing equivalence: for `w ≠ 0`, `[a, b, w] = 0 ↔ a * b = b * a`! -/
theorem oct_transverse_associator_eq_commutator (a b w : Oct)
    (ha : a.c4 = 0 ∧ a.c5 = 0 ∧ a.c6 = 0 ∧ a.c7 = 0)
    (hb : b.c4 = 0 ∧ b.c5 = 0 ∧ b.c6 = 0 ∧ b.c7 = 0)
    (hw : w.c0 = 0 ∧ w.c1 = 0 ∧ w.c2 = 0 ∧ w.c3 = 0) :
    (Oct.assoc a b w = (a * b - b * a) * w) ∧
    (w ≠ 0 → (Oct.assoc a b w = 0 ↔ a * b = b * a)) := by
  rcases ha with ⟨ha4, ha5, ha6, ha7⟩
  rcases hb with ⟨hb4, hb5, hb6, hb7⟩
  rcases hw with ⟨hw0, hw1, hw2, hw3⟩
  have hid : Oct.assoc a b w = (a * b - b * a) * w := by
    ext <;> simp [Oct.assoc, ha4, ha5, ha6, ha7, hb4, hb5, hb6, hb7, hw0, hw1, hw2, hw3] <;> ring
  refine ⟨hid, ?_⟩
  intro hw_ne
  rw [hid]
  constructor
  · intro h0
    have hn : Oct.normSq ((a * b - b * a) * w) = 0 := by rw [h0]; simp [Oct.normSq]
    rw [o_normSq_mul] at hn
    have hwn : Oct.normSq w ≠ 0 := fun hzw => hw_ne (oct_eq_zero_of_normSq_eq_zero hzw)
    have hcn : Oct.normSq (a * b - b * a) = 0 := (mul_eq_zero.mp hn).resolve_right hwn
    exact sub_eq_zero.mp (oct_eq_zero_of_normSq_eq_zero hcn)
  · intro hcomm
    rw [hcomm, sub_self]
    ext <;> simp

/-! ### Part 4: Octonionic Bell Product, Hurwitz Norm & Tsirelson Wall (`thm:7d_foundations_audit`(1)–(2)) -/

private lemma oct_cauchy_schwarz (x y : Oct) :
    (octDot x y) ^ 2 ≤ Oct.normSq x * Oct.normSq y := by
  have hdiff : Oct.normSq x * Oct.normSq y - (octDot x y) ^ 2 =
      (x.c0 * y.c1 - x.c1 * y.c0) ^ 2 + (x.c0 * y.c2 - x.c2 * y.c0) ^ 2 +
      (x.c0 * y.c3 - x.c3 * y.c0) ^ 2 + (x.c0 * y.c4 - x.c4 * y.c0) ^ 2 +
      (x.c0 * y.c5 - x.c5 * y.c0) ^ 2 + (x.c0 * y.c6 - x.c6 * y.c0) ^ 2 +
      (x.c0 * y.c7 - x.c7 * y.c0) ^ 2 +
      (x.c1 * y.c2 - x.c2 * y.c1) ^ 2 + (x.c1 * y.c3 - x.c3 * y.c1) ^ 2 +
      (x.c1 * y.c4 - x.c4 * y.c1) ^ 2 + (x.c1 * y.c5 - x.c5 * y.c1) ^ 2 +
      (x.c1 * y.c6 - x.c6 * y.c1) ^ 2 + (x.c1 * y.c7 - x.c7 * y.c1) ^ 2 +
      (x.c2 * y.c3 - x.c3 * y.c2) ^ 2 + (x.c2 * y.c4 - x.c4 * y.c2) ^ 2 +
      (x.c2 * y.c5 - x.c5 * y.c2) ^ 2 + (x.c2 * y.c6 - x.c6 * y.c2) ^ 2 +
      (x.c2 * y.c7 - x.c7 * y.c2) ^ 2 +
      (x.c3 * y.c4 - x.c4 * y.c3) ^ 2 + (x.c3 * y.c5 - x.c5 * y.c3) ^ 2 +
      (x.c3 * y.c6 - x.c6 * y.c3) ^ 2 + (x.c3 * y.c7 - x.c7 * y.c3) ^ 2 +
      (x.c4 * y.c5 - x.c5 * y.c4) ^ 2 + (x.c4 * y.c6 - x.c6 * y.c4) ^ 2 +
      (x.c4 * y.c7 - x.c7 * y.c4) ^ 2 +
      (x.c5 * y.c6 - x.c6 * y.c5) ^ 2 + (x.c5 * y.c7 - x.c7 * y.c5) ^ 2 +
      (x.c6 * y.c7 - x.c7 * y.c6) ^ 2 := by
    unfold Oct.normSq octDot; ring
  have hnn : 0 ≤ Oct.normSq x * Oct.normSq y - (octDot x y) ^ 2 := by
    rw [hdiff]; positivity
  linarith

/-- **Hurwitz Norm Multiplicativity, 13-Variable Octonionic Bell Product, Euclidean Gram Identity &
Strict Tsirelson Wall (`thm:7d_foundations_audit`(1)–(2))**:
1. **16-variable Hurwitz norm multiplicativity:** `|x * y|² = |x|² |y|²` for all `x, y ∈ 𝕆`;
2. **13-variable octonionic Bell product & Gram identity:** For all `a, b ∈ Im(ℍ₀)` and all
   `Λ ∈ Im(𝕆)` (`Λ = Λ₃ + Λ₄`):
   - `Re[(a * Λ) * (Λ * b)] = |Λ|² ⟨a, b⟩ = ⟨conj(a * Λ), Λ * b⟩_{ℝ⁸}`;
   - `|conj(a * Λ)|² = |a|² |Λ|²` and `|Λ * b|² = |Λ|² |b|²`;
   - `Im[(a * Λ) * (Λ * b)] = (|Λ₄|² - |Λ₃|²) (a ×₇ b) + 2 ((a ×₇ b) * Λ₃) * Λ₄`;
3. **Strict Tsirelson CHSH bound:** For ANY four unit octonionic Gram vectors `u₀, u₁, v₀, v₁ ∈ S⁷`,
   `|⟨u₀, v₀⟩ + ⟨u₀, v₁⟩ + ⟨u₁, v₀⟩ - ⟨u₁, v₁⟩| ≤ 2√2`! -/
theorem oct_bell_product_and_tsirelson_gram
    (x y : Oct)
    (a b Λ : Oct)
    (ha : a.c0 = 0 ∧ a.c4 = 0 ∧ a.c5 = 0 ∧ a.c6 = 0 ∧ a.c7 = 0)
    (hb : b.c0 = 0 ∧ b.c4 = 0 ∧ b.c5 = 0 ∧ b.c6 = 0 ∧ b.c7 = 0)
    (hΛ : Λ.c0 = 0)
    (u₀ u₁ v₀ v₁ : Oct)
    (hu₀ : Oct.normSq u₀ = 1) (hu₁ : Oct.normSq u₁ = 1)
    (hv₀ : Oct.normSq v₀ = 1) (hv₁ : Oct.normSq v₁ = 1) :
    let Λ₃ : Oct := ⟨0, Λ.c1, Λ.c2, Λ.c3, 0, 0, 0, 0⟩
    let Λ₄ : Oct := ⟨0, 0, 0, 0, Λ.c4, Λ.c5, Λ.c6, Λ.c7⟩
    (Oct.normSq (x * y) = Oct.normSq x * Oct.normSq y) ∧
    (((a * Λ) * (Λ * b)).c0 = Oct.normSq Λ * octDot a b) ∧
    (((a * Λ) * (Λ * b)).c0 = octDot (octConj (a * Λ)) (Λ * b)) ∧
    (Oct.normSq (octConj (a * Λ)) = Oct.normSq a * Oct.normSq Λ ∧
      Oct.normSq (Λ * b) = Oct.normSq Λ * Oct.normSq b) ∧
    (octIm ((a * Λ) * (Λ * b)) =
      (Oct.normSq Λ₄ - Oct.normSq Λ₃) • octCross7 a b +
        (2 : ℝ) • ((octCross7 a b * Λ₃) * Λ₄)) ∧
    (|octDot u₀ v₀ + octDot u₀ v₁ + octDot u₁ v₀ - octDot u₁ v₁| ≤ 2 * Real.sqrt 2) := by
  intro Λ₃ Λ₄
  rcases ha with ⟨ha0, ha4, ha5, ha6, ha7⟩
  rcases hb with ⟨hb0, hb4, hb5, hb6, hb7⟩
  have hRe : ((a * Λ) * (Λ * b)).c0 = Oct.normSq Λ * octDot a b := by
    have hΛΛb : Λ * (Λ * b) = (-Oct.normSq Λ) • b := by
      have h := o_conj_mul_left Λ b
      rw [o_conj_of_im hΛ, o_neg_mul] at h
      have := congr_arg Neg.neg h
      simpa [neg_smul] using this
    rw [o_re_mul_assoc a Λ (Λ * b), hΛΛb, o_mul_smul, Oct.smul_c0, o_im_mul_c0 ha0 hb0]
    ring
  have hGram : ((a * Λ) * (Λ * b)).c0 = octDot (octConj (a * Λ)) (Λ * b) :=
    (o_dot_conj_left (a * Λ) (Λ * b)).symm
  have hNorms : Oct.normSq (octConj (a * Λ)) = Oct.normSq a * Oct.normSq Λ ∧
      Oct.normSq (Λ * b) = Oct.normSq Λ * Oct.normSq b := by
    have hnc : Oct.normSq (octConj (a * Λ)) = Oct.normSq (a * Λ) := by
      unfold Oct.normSq octConj; ring
    exact ⟨by rw [hnc, o_normSq_mul], o_normSq_mul Λ b⟩
  have hIm : octIm ((a * Λ) * (Λ * b)) =
      (Oct.normSq Λ₄ - Oct.normSq Λ₃) • octCross7 a b +
        (2 : ℝ) • ((octCross7 a b * Λ₃) * Λ₄) := by
    ext <;> simp [octIm, octCross7, Oct.normSq, Λ₃, Λ₄,
      ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7, hΛ] <;> ring
  have hTsir : |octDot u₀ v₀ + octDot u₀ v₁ + octDot u₁ v₀ - octDot u₁ v₁| ≤ 2 * Real.sqrt 2 := by
    have hadd_r : ∀ p q r : Oct, octDot p (q + r) = octDot p q + octDot p r := by
      intro p q r; unfold octDot; simp; ring
    have hsub_r : ∀ p q r : Oct, octDot p (q - r) = octDot p q - octDot p r := by
      intro p q r; unfold octDot; simp; ring
    have hS : octDot u₀ v₀ + octDot u₀ v₁ + octDot u₁ v₀ - octDot u₁ v₁ =
        octDot u₀ (v₀ + v₁) + octDot u₁ (v₀ - v₁) := by
      rw [hadd_r, hsub_r]; ring
    have hcs1 : (octDot u₀ (v₀ + v₁)) ^ 2 ≤ Oct.normSq (v₀ + v₁) := by
      have h := oct_cauchy_schwarz u₀ (v₀ + v₁); rw [hu₀, one_mul] at h; exact h
    have hcs2 : (octDot u₁ (v₀ - v₁)) ^ 2 ≤ Oct.normSq (v₀ - v₁) := by
      have h := oct_cauchy_schwarz u₁ (v₀ - v₁); rw [hu₁, one_mul] at h; exact h
    have hpar : Oct.normSq (v₀ + v₁) + Oct.normSq (v₀ - v₁) = 4 := by
      have h : Oct.normSq (v₀ + v₁) + Oct.normSq (v₀ - v₁) =
          2 * Oct.normSq v₀ + 2 * Oct.normSq v₁ := by
        unfold Oct.normSq; simp; ring
      rw [h, hv₀, hv₁]; norm_num
    have hsq_le : (octDot u₀ (v₀ + v₁) + octDot u₁ (v₀ - v₁)) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have h2sqrt : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [h2sqrt]
      nlinarith [sq_nonneg (octDot u₀ (v₀ + v₁) - octDot u₁ (v₀ - v₁))]
    rw [hS]
    have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
    exact abs_le_of_sq_le_sq hsq_le hpos
  exact ⟨o_normSq_mul x y, hRe, hGram, hNorms, hIm, hTsir⟩

/-! ### Part 5: Gisin `E_{6(-26)}` Signaling & Albert `J₃(𝕆)` Sorkin `I₃ ≡ 0` (`thm:7d_foundations_audit`(1),(3)) -/

/-- **Exact Gisin `E_{6(-26)}` Boost Signaling Bias & Albert `J₃(𝕆)` Sorkin `I₃ ≡ 0`
(`thm:7d_foundations_audit`(1),(3))**:
1. For ALL boost parameters `λ : ℝ`, the normalized Bell-port signaling bias obeys
   `1 / (1 + exp(-4 λ)) - 1 / 2 = (1 / 2) tanh(2 λ)`, vanishing if and only if `λ = 0`;
2. At the `n = 1` threshold `λ = (3 / 4) ln 2`, the bias equals **`7 / 18`** identically;
3. For ALL `X ∈ J₃(𝕆)` (all 27 real degrees of freedom), Sorkin's third-order interference
   functional vanishes identically:
   `U_{I₃}(X) - (U_{E₁+E₂}(X) + U_{E₁+E₃}(X) + U_{E₂+E₃}(X)) + (U_{E₁}(X) + U_{E₂}(X) + U_{E₃}(X)) = 0`! -/
theorem gisin_signaling_and_j3o_peirce_sorkin (lam : ℝ) (X : J3Oct) :
    let E1 : J3Oct := ⟨1, 0, 0, 0, 0, 0⟩
    let E2 : J3Oct := ⟨0, 1, 0, 0, 0, 0⟩
    let E3 : J3Oct := ⟨0, 0, 1, 0, 0, 0⟩
    (1 / (1 + Real.exp (-4 * lam)) - 1 / 2 = (1 / 2) * Real.tanh (2 * lam)) ∧
    ((1 / (1 + Real.exp (-4 * lam)) - 1 / 2 = 0) ↔ lam = 0) ∧
    (1 / (1 + Real.exp (-4 * ((3 / 4 : ℝ) * Real.log 2))) - 1 / 2 = (7 / 18 : ℝ)) ∧
    (jQuadRep (1 : J3Oct) X -
        (jQuadRep (E1 + E2) X + jQuadRep (E1 + E3) X + jQuadRep (E2 + E3) X) +
        (jQuadRep E1 X + jQuadRep E2 X + jQuadRep E3 X) = 0) := by
  intro E1 E2 E3
  have hgisin : 1 / (1 + Real.exp (-4 * lam)) - 1 / 2 = (1 / 2) * Real.tanh (2 * lam) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : 0 < Real.exp (2 * lam) := Real.exp_pos (2 * lam)
    have he2 : 0 < Real.exp (-(2 * lam)) := Real.exp_pos (-(2 * lam))
    have he4 : Real.exp (-4 * lam) = Real.exp (-(2 * lam)) * Real.exp (-(2 * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : Real.exp (2 * lam) * Real.exp (-(2 * lam)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden1 : 1 + Real.exp (-4 * lam) ≠ 0 := by positivity
    have hden2 : Real.exp (2 * lam) + Real.exp (-(2 * lam)) ≠ 0 := by positivity
    rw [he4]
    field_simp [hden1, hden2]
    nlinarith [hprod]
  have hzero_iff : (1 / (1 + Real.exp (-4 * lam)) - 1 / 2 = 0) ↔ lam = 0 := by
    have hden : 1 + Real.exp (-4 * lam) ≠ 0 := by positivity
    constructor
    · intro h
      have heq : Real.exp (-4 * lam) = 1 := by
        field_simp [hden] at h
        have hneg : -(4 * lam) = -4 * lam := by ring
        rw [hneg] at h
        linarith
      have h0 : -4 * lam = 0 := Real.exp_injective (by simpa [Real.exp_zero] using heq)
      linarith
    · intro h; rw [h]; norm_num
  have h718 : 1 / (1 + Real.exp (-4 * ((3 / 4 : ℝ) * Real.log 2))) - 1 / 2 = (7 / 18 : ℝ) := by
    have harg : -4 * ((3 / 4 : ℝ) * Real.log 2) = -(Real.log ((2 : ℝ) ^ (3 : ℕ))) := by
      rw [Real.log_pow]; push_cast; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (3 : ℕ))]
    norm_num
  have hsorkin : jQuadRep (1 : J3Oct) X -
      (jQuadRep (E1 + E2) X + jQuadRep (E1 + E3) X + jQuadRep (E2 + E3) X) +
      (jQuadRep E1 X + jQuadRep E2 X + jQuadRep E3 X) = 0 := by
    have hmul0 : ∀ a : Oct, (0 : Oct) * a = 0 := fun a => by ext <;> simp
    have h0mul : ∀ a : Oct, a * (0 : Oct) = 0 := fun a => by ext <;> simp
    have hcz : octConj (0 : Oct) = 0 := by ext <;> simp
    have hdzl : ∀ a : Oct, octDot 0 a = 0 := fun a => by simp [octDot]
    have hdzr : ∀ a : Oct, octDot a 0 = 0 := fun a => by simp [octDot]
    have hns0 : Oct.normSq (0 : Oct) = 0 := by simp [Oct.normSq]
    have hdiag_jSq : ∀ a1 a2 a3 : ℝ,
        J3Oct.jSq ⟨a1, a2, a3, 0, 0, 0⟩ = ⟨a1 ^ 2, a2 ^ 2, a3 ^ 2, 0, 0, 0⟩ := by
      intro a1 a2 a3
      apply J3Oct.ext
      · simp only [J3Oct.jSq, hns0, add_zero]
      · simp only [J3Oct.jSq, hns0, add_zero]
      · simp only [J3Oct.jSq, hns0, add_zero]
      · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
      · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
      · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
    have hdiag_jMul : ∀ (b1 b2 b3 : ℝ) (Y : J3Oct),
        J3Oct.jMul ⟨b1, b2, b3, 0, 0, 0⟩ Y =
          ⟨b1 * Y.d1, b2 * Y.d2, b3 * Y.d3,
            ((b2 + b3) / 2) • Y.x1, ((b3 + b1) / 2) • Y.x2, ((b1 + b2) / 2) • Y.x3⟩ := by
      intro b1 b2 b3 Y
      apply J3Oct.ext
      · simp only [J3Oct.jMul, hdzl, add_zero]
      · simp only [J3Oct.jMul, hdzl, add_zero]
      · simp only [J3Oct.jMul, hdzl, add_zero]
      · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
      · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
      · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
    have hdiag_quad : ∀ a1 a2 a3 : ℝ,
        jQuadRep (⟨a1, a2, a3, 0, 0, 0⟩ : J3Oct) X =
          ⟨a1 ^ 2 * X.d1, a2 ^ 2 * X.d2, a3 ^ 2 * X.d3,
            (a2 * a3) • X.x1, (a3 * a1) • X.x2, (a1 * a2) • X.x3⟩ := by
      intro a1 a2 a3
      rw [jQuadRep, hdiag_jSq, hdiag_jMul, hdiag_jMul, hdiag_jMul]
      apply J3Oct.ext
      · change 2 * (a1 * (a1 * X.d1)) - a1 ^ 2 * X.d1 = a1 ^ 2 * X.d1; ring
      · change 2 * (a2 * (a2 * X.d2)) - a2 ^ 2 * X.d2 = a2 ^ 2 * X.d2; ring
      · change 2 * (a3 * (a3 * X.d3)) - a3 ^ 2 * X.d3 = a3 ^ 2 * X.d3; ring
      · change (2 : ℝ) • (((a2 + a3) / 2) • (((a2 + a3) / 2) • X.x1)) -
            ((a2 ^ 2 + a3 ^ 2) / 2) • X.x1 = (a2 * a3) • X.x1; module
      · change (2 : ℝ) • (((a3 + a1) / 2) • (((a3 + a1) / 2) • X.x2)) -
            ((a3 ^ 2 + a1 ^ 2) / 2) • X.x2 = (a3 * a1) • X.x2; module
      · change (2 : ℝ) • (((a1 + a2) / 2) • (((a1 + a2) / 2) • X.x3)) -
            ((a1 ^ 2 + a2 ^ 2) / 2) • X.x3 = (a1 * a2) • X.x3; module
    have h1_eq : (1 : J3Oct) = ⟨1, 1, 1, 0, 0, 0⟩ := rfl
    have hE12 : E1 + E2 = ⟨1, 1, 0, 0, 0, 0⟩ := by
      apply J3Oct.ext
      · change (1 : ℝ) + 0 = 1; norm_num
      · change (0 : ℝ) + 1 = 1; norm_num
      · change (0 : ℝ) + 0 = 0; norm_num
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
    have hE13 : E1 + E3 = ⟨1, 0, 1, 0, 0, 0⟩ := by
      apply J3Oct.ext
      · change (1 : ℝ) + 0 = 1; norm_num
      · change (0 : ℝ) + 0 = 0; norm_num
      · change (0 : ℝ) + 1 = 1; norm_num
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
    have hE23 : E2 + E3 = ⟨0, 1, 1, 0, 0, 0⟩ := by
      apply J3Oct.ext
      · change (0 : ℝ) + 0 = 0; norm_num
      · change (1 : ℝ) + 0 = 1; norm_num
      · change (0 : ℝ) + 1 = 1; norm_num
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
      · change (0 : Oct) + 0 = 0; module
    rw [h1_eq, hE12, hE13, hE23, hdiag_quad 1 1 1, hdiag_quad 1 1 0, hdiag_quad 1 0 1,
        hdiag_quad 0 1 1, hdiag_quad 1 0 0, hdiag_quad 0 1 0, hdiag_quad 0 0 1]
    apply J3Oct.ext
    · change 1 ^ 2 * X.d1 - (1 ^ 2 * X.d1 + 1 ^ 2 * X.d1 + 0 ^ 2 * X.d1) +
        (1 ^ 2 * X.d1 + 0 ^ 2 * X.d1 + 0 ^ 2 * X.d1) = 0; ring
    · change 1 ^ 2 * X.d2 - (1 ^ 2 * X.d2 + 0 ^ 2 * X.d2 + 1 ^ 2 * X.d2) +
        (0 ^ 2 * X.d2 + 1 ^ 2 * X.d2 + 0 ^ 2 * X.d2) = 0; ring
    · change 1 ^ 2 * X.d3 - (0 ^ 2 * X.d3 + 1 ^ 2 * X.d3 + 1 ^ 2 * X.d3) +
        (0 ^ 2 * X.d3 + 0 ^ 2 * X.d3 + 1 ^ 2 * X.d3) = 0; ring
    · change (1 * 1 : ℝ) • X.x1 - ((1 * 0 : ℝ) • X.x1 + (0 * 1 : ℝ) • X.x1 + (1 * 1 : ℝ) • X.x1) +
        ((0 * 0 : ℝ) • X.x1 + (1 * 0 : ℝ) • X.x1 + (0 * 1 : ℝ) • X.x1) = 0; module
    · change (1 * 1 : ℝ) • X.x2 - ((0 * 1 : ℝ) • X.x2 + (1 * 1 : ℝ) • X.x2 + (1 * 0 : ℝ) • X.x2) +
        ((0 * 1 : ℝ) • X.x2 + (0 * 0 : ℝ) • X.x2 + (1 * 0 : ℝ) • X.x2) = 0; module
    · change (1 * 1 : ℝ) • X.x3 - ((1 * 1 : ℝ) • X.x3 + (1 * 0 : ℝ) • X.x3 + (0 * 1 : ℝ) • X.x3) +
        ((1 * 0 : ℝ) • X.x3 + (0 * 1 : ℝ) • X.x3 + (0 * 0 : ℝ) • X.x3) = 0; module
  exact ⟨hgisin, hzero_iff, h718, hsorkin⟩

/-! ### Part 6: Exact `g₂ = Der(𝕆)` & Stabilizer Chain (`thm:g2_stabilizer_chain`) -/

/-- Action of a `7×7` real matrix `D` on `Im(𝕆)` (extending by `D(1) = 0` on `Oct`). -/
def applyMat7 (D : Matrix (Fin 7) (Fin 7) ℝ) (x : Oct) : Oct :=
  ⟨0,
   D 0 0 * x.c1 + D 0 1 * x.c2 + D 0 2 * x.c3 + D 0 3 * x.c4 + D 0 4 * x.c5 + D 0 5 * x.c6 + D 0 6 * x.c7,
   D 1 0 * x.c1 + D 1 1 * x.c2 + D 1 2 * x.c3 + D 1 3 * x.c4 + D 1 4 * x.c5 + D 1 5 * x.c6 + D 1 6 * x.c7,
   D 2 0 * x.c1 + D 2 1 * x.c2 + D 2 2 * x.c3 + D 2 3 * x.c4 + D 2 4 * x.c5 + D 2 5 * x.c6 + D 2 6 * x.c7,
   D 3 0 * x.c1 + D 3 1 * x.c2 + D 3 2 * x.c3 + D 3 3 * x.c4 + D 3 4 * x.c5 + D 3 5 * x.c6 + D 3 6 * x.c7,
   D 4 0 * x.c1 + D 4 1 * x.c2 + D 4 2 * x.c3 + D 4 3 * x.c4 + D 4 4 * x.c5 + D 4 5 * x.c6 + D 4 6 * x.c7,
   D 5 0 * x.c1 + D 5 1 * x.c2 + D 5 2 * x.c3 + D 5 3 * x.c4 + D 5 4 * x.c5 + D 5 5 * x.c6 + D 5 6 * x.c7,
   D 6 0 * x.c1 + D 6 1 * x.c2 + D 6 2 * x.c3 + D 6 3 * x.c4 + D 6 4 * x.c5 + D 6 5 * x.c6 + D 6 6 * x.c7⟩

/-- Derivation predicate `D ∈ Der(𝕆)` on Paper II's Fano octonions `Oct`. -/
def IsOctDeriv (D : Matrix (Fin 7) (Fin 7) ℝ) : Prop :=
  ∀ x y : Oct, applyMat7 D (x * y) = applyMat7 D x * y + x * applyMat7 D y

private def vec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2

private def vec7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6

private def vec8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7

private def vec14 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : α) : Fin 14 → α
  | ⟨0, _⟩ => a0   | ⟨1, _⟩ => a1   | ⟨2, _⟩ => a2   | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4   | ⟨5, _⟩ => a5   | ⟨6, _⟩ => a6   | ⟨7, _⟩ => a7
  | ⟨8, _⟩ => a8   | ⟨9, _⟩ => a9   | ⟨10, _⟩ => a10 | ⟨11, _⟩ => a11
  | ⟨12, _⟩ => a12 | ⟨13, _⟩ => a13

/-- Canonical complex structure `J_{e₇} = e₇ ×₇ ·` on `Im(𝕆)` (`J_{e₇}² = -P_{e₇⊥}`). -/
def matJ7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (vec7
    (vec7   0   0   0   0   0   1   0)
    (vec7   0   0   0   0 (-1)  0   0)
    (vec7   0   0   0 (-1)  0   0   0)
    (vec7   0   0   1   0   0   0   0)
    (vec7   0   1   0   0   0   0   0)
    (vec7 (-1)  0   0   0   0   0   0)
    (vec7   0   0   0   0   0   0   0))

/-- Exact 14-parameter skew-symmetric matrix parametrization of `g₂ = Der(𝕆)` on Paper II's
Fano triples, indexed by the 14 free upper-triangular coordinates
`(d24, d25, d26, d27, d34, d35, d36, d37, d45, d46, d47, d56, d57, d67)`. -/
def g2Param (p : Fin 14 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  let d12 := p 11 - p 10
  let d13 := p 9 + p 12
  let d14 := p 3 - p 6
  let d15 := -p 2 - p 7
  let d16 := p 1 + p 4
  let d17 := p 5 - p 0
  let d23 := p 13 - p 8
  Matrix.of (vec7
    (vec7    0     d12    d13    d14    d15    d16    d17)
    (vec7 (-d12)    0     d23   (p 0)  (p 1)  (p 2)  (p 3))
    (vec7 (-d13) (-d23)    0    (p 4)  (p 5)  (p 6)  (p 7))
    (vec7 (-d14) (-p 0) (-p 4)    0    (p 8)  (p 9) (p 10))
    (vec7 (-d15) (-p 1) (-p 5) (-p 8)    0   (p 11) (p 12))
    (vec7 (-d16) (-p 2) (-p 6) (-p 9) (-p 11)   0   (p 13))
    (vec7 (-d17) (-p 3) (-p 7) (-p 10) (-p 12) (-p 13) 0))

/-- Exact 8-parameter parametrization of `Stab_{g₂}(e₇) ≅ su(3)` by
`(d25, d26, d34, d35, d36, d45, d46, d56)`. -/
def su3Param (q : Fin 8 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (vec7
    (vec7      0         (q 7)    (q 6)   (-q 4)   (-q 1) (q 0 + q 2) 0)
    (vec7   (-q 7)         0     (-q 5)    (q 3)    (q 0)    (q 1)    0)
    (vec7   (-q 6)       (q 5)      0      (q 2)    (q 3)    (q 4)    0)
    (vec7    (q 4)      (-q 3)   (-q 2)      0      (q 5)    (q 6)    0)
    (vec7    (q 1)      (-q 0)   (-q 3)   (-q 5)      0      (q 7)    0)
    (vec7 (-(q 0 + q 2)) (-q 1)  (-q 4)   (-q 6)   (-q 7)      0      0)
    (vec7      0           0        0        0        0        0      0))

/-- Exact 3-parameter `su(2)_int ⊂ Stab_{g₂}(ℍ₀)` acting trivially on `ℍ₀ = span{1,e₁,e₂,e₃}`
and purely on the transverse doublet `ℍ₀ e₄ = span{e₄,e₅,e₆,e₇}`. -/
def su2IntParam (a : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (vec7
    (vec7 0 0 0    0      0      0      0)
    (vec7 0 0 0    0      0      0      0)
    (vec7 0 0 0    0      0      0      0)
    (vec7 0 0 0    0    (a 0)  (a 1)  (a 2))
    (vec7 0 0 0 (-a 0)    0    (a 2) (-a 1))
    (vec7 0 0 0 (-a 1) (-a 2)    0    (a 0))
    (vec7 0 0 0 (-a 2)  (a 1) (-a 0)    0))

/-- Exact 3-parameter `su(2)_diag ⊂ Stab_{g₂}(ℍ₀)` commuting with `su(2)_int`. -/
def su2DiagParam (b : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (vec7
    (vec7    0      (-2 * b 2)  (2 * b 1)    0      0      0      0)
    (vec7 (2 * b 2)     0      (-2 * b 0)    0      0      0      0)
    (vec7 (-2 * b 1) (2 * b 0)     0         0      0      0      0)
    (vec7    0          0          0         0    (b 0)  (b 1)  (b 2))
    (vec7    0          0          0      (-b 0)    0   (-b 2)  (b 1))
    (vec7    0          0          0      (-b 1)  (b 2)    0   (-b 0))
    (vec7    0          0          0      (-b 2) (-b 1)  (b 0)    0))

/-- Exact 3-parameter joint stabilizer `Stab_{g₂}(ℍ₀, e₇) ≅ so(3)` by `(d45, d46, d56)`. -/
def so3Param (c : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (vec7
    (vec7    0     (c 2)  (c 1)    0      0      0   0)
    (vec7 (-c 2)     0   (-c 0)    0      0      0   0)
    (vec7 (-c 1)   (c 0)    0      0      0      0   0)
    (vec7    0       0      0      0    (c 0)  (c 1) 0)
    (vec7    0       0      0   (-c 0)    0    (c 2) 0)
    (vec7    0       0      0   (-c 1) (-c 2)    0   0)
    (vec7    0       0      0      0      0      0   0))

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma fin7_cases {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ i : Fin 7, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private lemma applyMat7_g2Param (p : Fin 14 → ℝ) (x : Oct) :
    applyMat7 (g2Param p) x =
      ⟨0,
       (p 11 - p 10) * x.c2 + (p 9 + p 12) * x.c3 + (p 3 - p 6) * x.c4 +
         (-p 2 - p 7) * x.c5 + (p 1 + p 4) * x.c6 + (p 5 - p 0) * x.c7,
       -(p 11 - p 10) * x.c1 + (p 13 - p 8) * x.c3 + p 0 * x.c4 + p 1 * x.c5 + p 2 * x.c6 + p 3 * x.c7,
       -(p 9 + p 12) * x.c1 - (p 13 - p 8) * x.c2 + p 4 * x.c4 + p 5 * x.c5 + p 6 * x.c6 + p 7 * x.c7,
       -(p 3 - p 6) * x.c1 - p 0 * x.c2 - p 4 * x.c3 + p 8 * x.c5 + p 9 * x.c6 + p 10 * x.c7,
       -(-p 2 - p 7) * x.c1 - p 1 * x.c2 - p 5 * x.c3 - p 8 * x.c4 + p 11 * x.c6 + p 12 * x.c7,
       -(p 1 + p 4) * x.c1 - p 2 * x.c2 - p 6 * x.c3 - p 9 * x.c4 - p 11 * x.c5 + p 13 * x.c7,
       -(p 5 - p 0) * x.c1 - p 3 * x.c2 - p 7 * x.c3 - p 10 * x.c4 - p 12 * x.c5 - p 13 * x.c6⟩ := by
  ext
  · rfl
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring
  · dsimp only [applyMat7, g2Param, Matrix.of_apply, vec7]; ring

private lemma isOctDeriv_g2Param_c03 (p : Fin 14 → ℝ) (x y : Oct) :
    (applyMat7 (g2Param p) (x * y)).c0 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c0 ∧
    (applyMat7 (g2Param p) (x * y)).c1 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c1 ∧
    (applyMat7 (g2Param p) (x * y)).c2 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c2 ∧
    (applyMat7 (g2Param p) (x * y)).c3 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c3 := by
  rw [applyMat7_g2Param, applyMat7_g2Param, applyMat7_g2Param]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Oct.add_c0, Oct.mul_c0]; ring
  · simp only [Oct.add_c1, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring
  · simp only [Oct.add_c2, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring
  · simp only [Oct.add_c3, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring

private lemma isOctDeriv_g2Param_c47 (p : Fin 14 → ℝ) (x y : Oct) :
    (applyMat7 (g2Param p) (x * y)).c4 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c4 ∧
    (applyMat7 (g2Param p) (x * y)).c5 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c5 ∧
    (applyMat7 (g2Param p) (x * y)).c6 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c6 ∧
    (applyMat7 (g2Param p) (x * y)).c7 = (applyMat7 (g2Param p) x * y + x * applyMat7 (g2Param p) y).c7 := by
  rw [applyMat7_g2Param, applyMat7_g2Param, applyMat7_g2Param]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Oct.add_c4, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring
  · simp only [Oct.add_c5, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring
  · simp only [Oct.add_c6, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring
  · simp only [Oct.add_c7, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring

private lemma isOctDeriv_g2Param (p : Fin 14 → ℝ) : IsOctDeriv (g2Param p) := by
  intro x y
  have h03 := isOctDeriv_g2Param_c03 p x y
  have h47 := isOctDeriv_g2Param_c47 p x y
  ext
  · exact h03.1
  · exact h03.2.1
  · exact h03.2.2.1
  · exact h03.2.2.2
  · exact h47.1
  · exact h47.2.1
  · exact h47.2.2.1
  · exact h47.2.2.2

private def octBasis7 : Fin 7 → Oct :=
  vec7 Oct.oe1 Oct.oe2 Oct.oe3 Oct.oe4 Oct.oe5 Oct.oe6 Oct.oe7

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma applyMat7_basis (D : Matrix (Fin 7) (Fin 7) ℝ) (i : Fin 7) :
    applyMat7 D (octBasis7 i) = ⟨0, D 0 i, D 1 i, D 2 i, D 3 i, D 4 i, D 5 i, D 6 i⟩ := by
  refine fin7_cases
    (P := fun i => applyMat7 D (octBasis7 i) = ⟨0, D 0 i, D 1 i, D 2 i, D 3 i, D 4 i, D 5 i, D 6 i⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ i <;>
    (ext; · rfl
     all_goals (dsimp only [applyMat7, octBasis7, vec7, Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7]; ring))

private lemma isOctDeriv_skew {D : Matrix (Fin 7) (Fin 7) ℝ} (hD : IsOctDeriv D) :
    ∀ i j : Fin 7, D j i = -D i j := by
  intro i j
  have h := congr_arg Oct.c0 (hD (octBasis7 i) (octBasis7 j))
  rw [applyMat7_basis, applyMat7_basis] at h
  change 0 = (⟨0, D 0 i, D 1 i, D 2 i, D 3 i, D 4 i, D 5 i, D 6 i⟩ * octBasis7 j +
      octBasis7 i * ⟨0, D 0 j, D 1 j, D 2 j, D 3 j, D 4 j, D 5 j, D 6 j⟩).c0 at h
  revert h
  refine fin7_cases
    (P := fun i => ∀ j : Fin 7,
      0 = (⟨0, D 0 i, D 1 i, D 2 i, D 3 i, D 4 i, D 5 i, D 6 i⟩ * octBasis7 j +
        octBasis7 i * ⟨0, D 0 j, D 1 j, D 2 j, D 3 j, D 4 j, D 5 j, D 6 j⟩).c0 →
      D j i = -D i j)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro h; dsimp only [octBasis7, vec7, Oct.add_c0, Oct.mul_c0,
       Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7] at h; linarith)

private def g2Coords (D : Matrix (Fin 7) (Fin 7) ℝ) : Fin 14 → ℝ :=
  vec14 (D 1 3) (D 1 4) (D 1 5) (D 1 6) (D 2 3) (D 2 4) (D 2 5) (D 2 6)
        (D 3 4) (D 3 5) (D 3 6) (D 4 5) (D 4 6) (D 5 6)

private lemma isOctDeriv_eq_g2Param {D : Matrix (Fin 7) (Fin 7) ℝ} (hD : IsOctDeriv D) :
    D = g2Param (g2Coords D) := by
  have hsk := isOctDeriv_skew hD
  have h12_4 := congr_arg Oct.c4 (hD Oct.oe1 Oct.oe2)
  have h12_5 := congr_arg Oct.c5 (hD Oct.oe1 Oct.oe2)
  have h12_6 := congr_arg Oct.c6 (hD Oct.oe1 Oct.oe2)
  have h12_7 := congr_arg Oct.c7 (hD Oct.oe1 Oct.oe2)
  have h14_6 := congr_arg Oct.c6 (hD Oct.oe1 Oct.oe4)
  have h14_7 := congr_arg Oct.c7 (hD Oct.oe1 Oct.oe4)
  have h24_7 := congr_arg Oct.c7 (hD Oct.oe2 Oct.oe4)
  simp [applyMat7, Oct.oe1, Oct.oe2, Oct.oe4] at h12_4 h12_5 h12_6 h12_7 h14_6 h14_7 h24_7
  have hd01 : D 0 1 = D 4 5 - D 3 6 := by linarith [h14_6, hsk 0 1, hsk 3 6, hsk 4 5]
  have hd02 : D 0 2 = D 3 5 + D 4 6 := by linarith [h14_7, hsk 0 2, hsk 3 5, hsk 4 6]
  have hd03 : D 0 3 = D 1 6 - D 2 5 := by linarith [h12_6, hsk 0 3, hsk 1 6, hsk 2 5]
  have hd04 : D 0 4 = -D 1 5 - D 2 6 := by linarith [h12_7, hsk 0 4, hsk 1 5, hsk 2 6]
  have hd05 : D 0 5 = D 1 4 + D 2 3 := by linarith [h12_4, hsk 0 5, hsk 1 4, hsk 2 3]
  have hd06 : D 0 6 = D 2 4 - D 1 3 := by linarith [h12_5, hsk 0 6, hsk 2 4, hsk 1 3]
  have hd12 : D 1 2 = D 5 6 - D 3 4 := by linarith [h24_7, hsk 1 2, hsk 5 6, hsk 3 4]
  have hd10 : D 1 0 = -(D 4 5 - D 3 6) := by linarith [hd01, hsk 0 1]
  have hd20 : D 2 0 = -(D 3 5 + D 4 6) := by linarith [hd02, hsk 0 2]
  have hd30 : D 3 0 = -(D 1 6 - D 2 5) := by linarith [hd03, hsk 0 3]
  have hd40 : D 4 0 = -(-D 1 5 - D 2 6) := by linarith [hd04, hsk 0 4]
  have hd50 : D 5 0 = -(D 1 4 + D 2 3) := by linarith [hd05, hsk 0 5]
  have hd60 : D 6 0 = -(D 2 4 - D 1 3) := by linarith [hd06, hsk 0 6]
  have hd21 : D 2 1 = -(D 5 6 - D 3 4) := by linarith [hd12, hsk 1 2]
  have hdiag : ∀ i : Fin 7, D i i = 0 := fun i => by linarith [hsk i i]
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, D i j = g2Param (g2Coords D) i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [g2Param, g2Coords, Matrix.of_apply, vec7, vec14])
  all_goals first
    | exact hdiag _
    | exact hsk _ _
    | exact hd01 | exact hd02 | exact hd03 | exact hd04 | exact hd05 | exact hd06 | exact hd12
    | exact hd10 | exact hd20 | exact hd30 | exact hd40 | exact hd50 | exact hd60 | exact hd21

private lemma g2Param_injective {p q : Fin 14 → ℝ} (h : g2Param p = g2Param q) : p = q := by
  funext k
  fin_cases k
  · exact congr_fun (congr_fun h 1) 3
  · exact congr_fun (congr_fun h 1) 4
  · exact congr_fun (congr_fun h 1) 5
  · exact congr_fun (congr_fun h 1) 6
  · exact congr_fun (congr_fun h 2) 3
  · exact congr_fun (congr_fun h 2) 4
  · exact congr_fun (congr_fun h 2) 5
  · exact congr_fun (congr_fun h 2) 6
  · exact congr_fun (congr_fun h 3) 4
  · exact congr_fun (congr_fun h 3) 5
  · exact congr_fun (congr_fun h 3) 6
  · exact congr_fun (congr_fun h 4) 5
  · exact congr_fun (congr_fun h 4) 6
  · exact congr_fun (congr_fun h 5) 6

private lemma su3Param_eq_g2Param (q : Fin 8 → ℝ) :
    su3Param q = g2Param (vec14 (q 3) (q 0) (q 1) 0 (q 2) (q 3) (q 4) 0 (q 5) (q 6) 0 (q 7) 0 0) := by
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, su3Param q i j = g2Param _ i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [su3Param, g2Param, Matrix.of_apply, vec7, vec14])
  all_goals ring

private lemma su2IntParam_eq_g2Param (a : Fin 3 → ℝ) :
    su2IntParam a = g2Param (vec14 0 0 0 0 0 0 0 0 (a 0) (a 1) (a 2) (a 2) (-a 1) (a 0)) := by
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, su2IntParam a i j = g2Param _ i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [su2IntParam, g2Param, Matrix.of_apply, vec7, vec14])
  all_goals ring

private lemma su2DiagParam_eq_g2Param (b : Fin 3 → ℝ) :
    su2DiagParam b = g2Param (vec14 0 0 0 0 0 0 0 0 (b 0) (b 1) (b 2) (-b 2) (b 1) (-b 0)) := by
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, su2DiagParam b i j = g2Param _ i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [su2DiagParam, g2Param, Matrix.of_apply, vec7, vec14])
  all_goals ring

private lemma so3Param_eq_g2Param (c : Fin 3 → ℝ) :
    so3Param c = g2Param (vec14 0 0 0 0 0 0 0 0 (c 0) (c 1) 0 (c 2) 0 0) := by
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, so3Param c i j = g2Param _ i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [so3Param, g2Param, Matrix.of_apply, vec7, vec14])
  all_goals ring

private lemma su3_comm_J7 (q : Fin 8 → ℝ) :
    su3Param q * matJ7 = matJ7 * su3Param q := by
  ext i j
  (refine fin7_cases (P := fun i => ∀ j, (su3Param q * matJ7) i j = (matJ7 * su3Param q) i j)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, sum_fin7, su3Param, matJ7, Matrix.of_apply, vec7])
  all_goals ring

private lemma su3_traces (q : Fin 8 → ℝ) :
    Matrix.trace (su3Param q) = 0 ∧ Matrix.trace (matJ7 * su3Param q) = 0 := by
  constructor
  · rw [Matrix.trace, sum_fin7]
    dsimp only [Matrix.diag, su3Param, Matrix.of_apply, vec7]; ring
  · rw [Matrix.trace, sum_fin7]
    simp only [Matrix.diag, Matrix.mul_apply, sum_fin7]
    dsimp only [su3Param, matJ7, Matrix.of_apply, vec7]; ring

private lemma su2_int_diag_comm (a b : Fin 3 → ℝ) :
    su2IntParam a * su2DiagParam b = su2DiagParam b * su2IntParam a := by
  ext i j
  refine fin7_cases (P := fun i => ∀ j, (su2IntParam a * su2DiagParam b) i j = (su2DiagParam b * su2IntParam a) i j)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
     dsimp only [su2IntParam, su2DiagParam, Matrix.of_apply, vec7];
     ring)

private lemma su2_int_brackets :
    let I1 := su2IntParam ![1, 0, 0]
    let I2 := su2IntParam ![0, 1, 0]
    let I3 := su2IntParam ![0, 0, 1]
    I1 * I2 - I2 * I1 = (-2 : ℝ) • I3 ∧
    I2 * I3 - I3 * I2 = (-2 : ℝ) • I1 ∧
    I3 * I1 - I1 * I3 = (-2 : ℝ) • I2 := by
  intro I1 I2 I3
  have h12 : I1 * I2 - I2 * I1 = (-2 : ℝ) • I3 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (I1 * I2 - I2 * I1) i j = ((-2 : ℝ) • I3) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [I1, I2, I3, su2IntParam, Matrix.of_apply, vec7];
       norm_num)
  have h23 : I2 * I3 - I3 * I2 = (-2 : ℝ) • I1 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (I2 * I3 - I3 * I2) i j = ((-2 : ℝ) • I1) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [I1, I2, I3, su2IntParam, Matrix.of_apply, vec7];
       norm_num)
  have h31 : I3 * I1 - I1 * I3 = (-2 : ℝ) • I2 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (I3 * I1 - I1 * I3) i j = ((-2 : ℝ) • I2) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [I1, I2, I3, su2IntParam, Matrix.of_apply, vec7];
       norm_num)
  exact ⟨h12, h23, h31⟩

private lemma su2_diag_brackets :
    let K1 := su2DiagParam ![1, 0, 0]
    let K2 := su2DiagParam ![0, 1, 0]
    let K3 := su2DiagParam ![0, 0, 1]
    K1 * K2 - K2 * K1 = (2 : ℝ) • K3 ∧
    K2 * K3 - K3 * K2 = (2 : ℝ) • K1 ∧
    K3 * K1 - K1 * K3 = (2 : ℝ) • K2 := by
  intro K1 K2 K3
  have h12 : K1 * K2 - K2 * K1 = (2 : ℝ) • K3 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (K1 * K2 - K2 * K1) i j = ((2 : ℝ) • K3) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [K1, K2, K3, su2DiagParam, Matrix.of_apply, vec7];
       norm_num)
  have h23 : K2 * K3 - K3 * K2 = (2 : ℝ) • K1 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (K2 * K3 - K3 * K2) i j = ((2 : ℝ) • K1) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [K1, K2, K3, su2DiagParam, Matrix.of_apply, vec7];
       norm_num)
  have h31 : K3 * K1 - K1 * K3 = (2 : ℝ) • K2 := by
    ext i j
    refine fin7_cases (P := fun i => ∀ j, (K3 * K1 - K1 * K3) i j = ((2 : ℝ) • K2) i j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul];
       rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin7, sum_fin7];
       dsimp only [K1, K2, K3, su2DiagParam, Matrix.of_apply, vec7];
       norm_num)
  exact ⟨h12, h23, h31⟩

private lemma so4_decomp_eq (a b : Fin 3 → ℝ) (p : Fin 14 → ℝ)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hp2 : p 2 = 0) (hp3 : p 3 = 0)
    (hp4 : p 4 = 0) (hp5 : p 5 = 0) (hp6 : p 6 = 0) (hp7 : p 7 = 0)
    (h8 : a 0 + b 0 = p 8) (h9 : a 1 + b 1 = p 9) (h10 : a 2 + b 2 = p 10)
    (h11 : a 2 - b 2 = p 11) (h12 : -a 1 + b 1 = p 12) (h13 : a 0 - b 0 = p 13) :
    g2Param p = su2IntParam a + su2DiagParam b := by
  ext i j
  refine fin7_cases (P := fun i => ∀ j, g2Param p i j = (su2IntParam a + su2DiagParam b) i j)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [Matrix.add_apply, su2IntParam, su2DiagParam, g2Param, Matrix.of_apply, vec7];
     linarith [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, h8, h9, h10, h11, h12, h13])

/-- **Exact 14D `g₂ = Der(𝕆)` Derivation Algebra & Complete Stabilizer Chain
(`thm:g2_stabilizer_chain`)**:
Directly on Paper II's canonical Fano triples:
1. **`g₂ = Der(𝕆)` (`dim = 14`):** `IsOctDeriv D ↔ ∃! p : Fin 14 → ℝ, D = g2Param p`;
2. **Color `Stab_{g₂}(e₇) ≅ su(3)` (`dim = 8`):**
   `(IsOctDeriv D ∧ ∀ i, D i 6 = 0) ↔ ∃! q : Fin 8 → ℝ, D = su3Param q`,
   and EVERY `D = su3Param q` commutes with `J_{e₇}` (`D * J_{e₇} = J_{e₇} * D`) with vanishing
   real and complex traces (`tr D = 0`, `tr(J_{e₇} D) = 0`);
3. **Quaternionic/weak `Stab_{g₂}(ℍ₀) ≅ so(4) = su(2)_int ⊕ su(2)_diag` (`dim = 6 = 3 + 3`):**
   `(IsOctDeriv D ∧ ∀ i j, 3 ≤ i.val → j.val < 3 → D i j = 0) ↔
     ∃! ab : (Fin 3 → ℝ) × (Fin 3 → ℝ), D = su2IntParam ab.1 + su2DiagParam ab.2`,
   where `su2IntParam a` vanishes identically on `ℍ₀`, EVERY `su2IntParam a` commutes with EVERY
   `su2DiagParam b`, and the basis generators of both ideals obey exact `su(2)` Lie brackets
   (`[I₁, I₂] = -2 I₃` cyclically and `[K₁, K₂] = 2 K₃` cyclically);
4. **Joint `Stab_{g₂}(ℍ₀, e₇) ≅ so(3)` (`dim = 3`):**
   `(IsOctDeriv D ∧ (∀ i j, 3 ≤ i.val → j.val < 3 → D i j = 0) ∧ (∀ i, D i 6 = 0)) ↔
     ∃! c : Fin 3 → ℝ, D = so3Param c`, matching the 11D double fibration `14 - 6 = 8`,
   `14 - 3 = 11`, `14 - 8 = 6`! -/
theorem g2_derivation_stabilizer_chain :
    (∀ D : Matrix (Fin 7) (Fin 7) ℝ, IsOctDeriv D ↔ ∃! p : Fin 14 → ℝ, D = g2Param p) ∧
    (∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ ∀ i : Fin 7, D i 6 = 0) ↔ ∃! q : Fin 8 → ℝ, D = su3Param q) ∧
    (∀ q : Fin 8 → ℝ,
      su3Param q * matJ7 = matJ7 * su3Param q ∧
      Matrix.trace (su3Param q) = 0 ∧
      Matrix.trace (matJ7 * su3Param q) = 0) ∧
    (∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ ∀ i j : Fin 7, 3 ≤ i.val → j.val < 3 → D i j = 0) ↔
        ∃! ab : (Fin 3 → ℝ) × (Fin 3 → ℝ), D = su2IntParam ab.1 + su2DiagParam ab.2) ∧
    (∀ a b : Fin 3 → ℝ,
      (∀ i j : Fin 7, i.val < 3 → j.val < 3 → su2IntParam a i j = 0) ∧
      su2IntParam a * su2DiagParam b = su2DiagParam b * su2IntParam a) ∧
    (let I1 := su2IntParam ![1, 0, 0]
     let I2 := su2IntParam ![0, 1, 0]
     let I3 := su2IntParam ![0, 0, 1]
     let K1 := su2DiagParam ![1, 0, 0]
     let K2 := su2DiagParam ![0, 1, 0]
     let K3 := su2DiagParam ![0, 0, 1]
     I1 * I2 - I2 * I1 = (-2 : ℝ) • I3 ∧
     I2 * I3 - I3 * I2 = (-2 : ℝ) • I1 ∧
     I3 * I1 - I1 * I3 = (-2 : ℝ) • I2 ∧
     K1 * K2 - K2 * K1 = (2 : ℝ) • K3 ∧
     K2 * K3 - K3 * K2 = (2 : ℝ) • K1 ∧
     K3 * K1 - K1 * K3 = (2 : ℝ) • K2) ∧
    (∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ (∀ i j : Fin 7, 3 ≤ i.val → j.val < 3 → D i j = 0) ∧
        (∀ i : Fin 7, D i 6 = 0)) ↔ ∃! c : Fin 3 → ℝ, D = so3Param c) := by
  have hg2 : ∀ D : Matrix (Fin 7) (Fin 7) ℝ, IsOctDeriv D ↔ ∃! p : Fin 14 → ℝ, D = g2Param p := by
    intro D
    constructor
    · intro hD
      refine ⟨g2Coords D, isOctDeriv_eq_g2Param hD, ?_⟩
      intro q hq
      exact g2Param_injective (hq.symm.trans (isOctDeriv_eq_g2Param hD))
    · rintro ⟨p, rfl, _⟩
      exact isOctDeriv_g2Param p
  have hsu3 : ∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ ∀ i : Fin 7, D i 6 = 0) ↔ ∃! q : Fin 8 → ℝ, D = su3Param q := by
    intro D
    constructor
    · rintro ⟨hD, he7⟩
      have hDp := isOctDeriv_eq_g2Param hD
      have hd16 : D 1 6 = 0 := he7 1
      have hd26 : D 2 6 = 0 := he7 2
      have hd36 : D 3 6 = 0 := he7 3
      have hd46 : D 4 6 = 0 := he7 4
      have hd56 : D 5 6 = 0 := he7 5
      have hd06 : D 0 6 = 0 := he7 0
      have hd13 : D 1 3 = D 2 4 := by
        have h := congr_fun (congr_fun hDp 0) 6
        dsimp only [g2Param, g2Coords, Matrix.of_apply, vec7, vec14] at h; linarith
      let q0 : Fin 8 → ℝ := vec8 (D 1 4) (D 1 5) (D 2 3) (D 2 4) (D 2 5) (D 3 4) (D 3 5) (D 4 5)
      refine ⟨q0, ?_, ?_⟩
      · dsimp only
        rw [su3Param_eq_g2Param]
        refine hDp.trans (congr_arg g2Param ?_)
        funext k; fin_cases k <;>
          simp only [g2Coords, q0, vec8, vec14, hd13, hd16, hd26, hd36, hd46, hd56]
      · intro q hq
        have hEq : su3Param q = D := hq.symm
        funext k; fin_cases k
        · exact congr_fun (congr_fun hEq 1) 4
        · exact congr_fun (congr_fun hEq 1) 5
        · exact congr_fun (congr_fun hEq 2) 3
        · exact congr_fun (congr_fun hEq 2) 4
        · exact congr_fun (congr_fun hEq 2) 5
        · exact congr_fun (congr_fun hEq 3) 4
        · exact congr_fun (congr_fun hEq 3) 5
        · exact congr_fun (congr_fun hEq 4) 5
    · rintro ⟨q, rfl, _⟩
      refine ⟨by rw [su3Param_eq_g2Param]; exact isOctDeriv_g2Param _, ?_⟩
      intro i; fin_cases i <;> rfl
  have hsu3_props : ∀ q : Fin 8 → ℝ,
      su3Param q * matJ7 = matJ7 * su3Param q ∧
      Matrix.trace (su3Param q) = 0 ∧
      Matrix.trace (matJ7 * su3Param q) = 0 := fun q =>
    ⟨su3_comm_J7 q, (su3_traces q).1, (su3_traces q).2⟩
  have hso4 : ∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ ∀ i j : Fin 7, 3 ≤ i.val → j.val < 3 → D i j = 0) ↔
        ∃! ab : (Fin 3 → ℝ) × (Fin 3 → ℝ), D = su2IntParam ab.1 + su2DiagParam ab.2 := by
    intro D
    constructor
    · rintro ⟨hD, hH0⟩
      have hDp := isOctDeriv_eq_g2Param hD
      have hsk := isOctDeriv_skew hD
      have hz13 : D 1 3 = 0 := by linarith [hH0 3 1 (by norm_num) (by norm_num), hsk 1 3]
      have hz14 : D 1 4 = 0 := by linarith [hH0 4 1 (by norm_num) (by norm_num), hsk 1 4]
      have hz15 : D 1 5 = 0 := by linarith [hH0 5 1 (by norm_num) (by norm_num), hsk 1 5]
      have hz16 : D 1 6 = 0 := by linarith [hH0 6 1 (by norm_num) (by norm_num), hsk 1 6]
      have hz23 : D 2 3 = 0 := by linarith [hH0 3 2 (by norm_num) (by norm_num), hsk 2 3]
      have hz24 : D 2 4 = 0 := by linarith [hH0 4 2 (by norm_num) (by norm_num), hsk 2 4]
      have hz25 : D 2 5 = 0 := by linarith [hH0 5 2 (by norm_num) (by norm_num), hsk 2 5]
      have hz26 : D 2 6 = 0 := by linarith [hH0 6 2 (by norm_num) (by norm_num), hsk 2 6]
      let a : Fin 3 → ℝ := vec3 ((D 3 4 + D 5 6) / 2) ((D 3 5 - D 4 6) / 2) ((D 3 6 + D 4 5) / 2)
      let b : Fin 3 → ℝ := vec3 ((D 3 4 - D 5 6) / 2) ((D 3 5 + D 4 6) / 2) ((D 3 6 - D 4 5) / 2)
      refine ⟨(a, b), ?_, ?_⟩
      · dsimp only
        exact hDp.trans (so4_decomp_eq a b (g2Coords D)
          hz13 hz14 hz15 hz16 hz23 hz24 hz25 hz26
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring)
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring)
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring)
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring)
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring)
          (by dsimp only [a, b, g2Coords, vec3, vec14]; ring))
      · rintro ⟨a', b'⟩ hab
        have hEq : su2IntParam a' + su2DiagParam b' = D := hab.symm
        have h34 : a' 0 + b' 0 = D 3 4 := congr_fun (congr_fun hEq 3) 4
        have h35 : a' 1 + b' 1 = D 3 5 := congr_fun (congr_fun hEq 3) 5
        have h36 : a' 2 + b' 2 = D 3 6 := congr_fun (congr_fun hEq 3) 6
        have h45 : a' 2 - b' 2 = D 4 5 := by
          have := congr_fun (congr_fun hEq 4) 5
          dsimp only [Matrix.add_apply, su2IntParam, su2DiagParam, Matrix.of_apply, vec7] at this; linarith
        have h46 : -a' 1 + b' 1 = D 4 6 := by
          have := congr_fun (congr_fun hEq 4) 6
          dsimp only [Matrix.add_apply, su2IntParam, su2DiagParam, Matrix.of_apply, vec7] at this; linarith
        have h56 : a' 0 - b' 0 = D 5 6 := by
          have := congr_fun (congr_fun hEq 5) 6
          dsimp only [Matrix.add_apply, su2IntParam, su2DiagParam, Matrix.of_apply, vec7] at this; linarith
        ext k
        · refine fin3_cases (P := fun k => a' k = a k) ?_ ?_ ?_ k <;> (dsimp only [a, vec3]; linarith)
        · refine fin3_cases (P := fun k => b' k = b k) ?_ ?_ ?_ k <;> (dsimp only [b, vec3]; linarith)
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      have hadd_d : IsOctDeriv (su2IntParam a + su2DiagParam b) := by
        intro x y
        have h1 : applyMat7 (su2IntParam a + su2DiagParam b) (x * y) =
            applyMat7 (su2IntParam a) (x * y) + applyMat7 (su2DiagParam b) (x * y) := by
          ext <;> simp [applyMat7] <;> ring
        have h2 : applyMat7 (su2IntParam a + su2DiagParam b) x =
            applyMat7 (su2IntParam a) x + applyMat7 (su2DiagParam b) x := by
          ext <;> simp [applyMat7] <;> ring
        have h3 : applyMat7 (su2IntParam a + su2DiagParam b) y =
            applyMat7 (su2IntParam a) y + applyMat7 (su2DiagParam b) y := by
          ext <;> simp [applyMat7] <;> ring
        have hdA : IsOctDeriv (su2IntParam a) := by rw [su2IntParam_eq_g2Param]; exact isOctDeriv_g2Param _
        have hdB : IsOctDeriv (su2DiagParam b) := by rw [su2DiagParam_eq_g2Param]; exact isOctDeriv_g2Param _
        rw [h1, h2, h3, hdA x y, hdB x y, o_add_mul, o_mul_add]
        module
      refine ⟨hadd_d, ?_⟩
      intro i j hi hj
      refine fin7_cases (P := fun i => ∀ j, 3 ≤ i.val → j.val < 3 → (su2IntParam a + su2DiagParam b) i j = 0)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hi hj <;>
        refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hi' hj'; first | omega | (dsimp only [Matrix.add_apply, su2IntParam, su2DiagParam, Matrix.of_apply, vec7]; ring))
  have hsu2_comm : ∀ a b : Fin 3 → ℝ,
      (∀ i j : Fin 7, i.val < 3 → j.val < 3 → su2IntParam a i j = 0) ∧
      su2IntParam a * su2DiagParam b = su2DiagParam b * su2IntParam a := by
    intro a b
    refine ⟨?_, su2_int_diag_comm a b⟩
    intro i j hi hj
    refine fin7_cases (P := fun i => ∀ j, i.val < 3 → j.val < 3 → su2IntParam a i j = 0)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hi hj <;>
      refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro hi' hj'; first | omega | rfl)
  have hsu2_brackets := And.intro su2_int_brackets.1 (And.intro su2_int_brackets.2.1
    (And.intro su2_int_brackets.2.2 (And.intro su2_diag_brackets.1
      (And.intro su2_diag_brackets.2.1 su2_diag_brackets.2.2))))
  have hso3 : ∀ D : Matrix (Fin 7) (Fin 7) ℝ,
      (IsOctDeriv D ∧ (∀ i j : Fin 7, 3 ≤ i.val → j.val < 3 → D i j = 0) ∧
        (∀ i : Fin 7, D i 6 = 0)) ↔ ∃! c : Fin 3 → ℝ, D = so3Param c := by
    intro D
    constructor
    · rintro ⟨hD, hH0, he7⟩
      have hDp := isOctDeriv_eq_g2Param hD
      have hsk := isOctDeriv_skew hD
      have hz13 : D 1 3 = 0 := by linarith [hH0 3 1 (by norm_num) (by norm_num), hsk 1 3]
      have hz14 : D 1 4 = 0 := by linarith [hH0 4 1 (by norm_num) (by norm_num), hsk 1 4]
      have hz15 : D 1 5 = 0 := by linarith [hH0 5 1 (by norm_num) (by norm_num), hsk 1 5]
      have hz16 : D 1 6 = 0 := he7 1
      have hz23 : D 2 3 = 0 := by linarith [hH0 3 2 (by norm_num) (by norm_num), hsk 2 3]
      have hz24 : D 2 4 = 0 := by linarith [hH0 4 2 (by norm_num) (by norm_num), hsk 2 4]
      have hz25 : D 2 5 = 0 := by linarith [hH0 5 2 (by norm_num) (by norm_num), hsk 2 5]
      have hz26 : D 2 6 = 0 := he7 2
      have hz36 : D 3 6 = 0 := he7 3
      have hz46 : D 4 6 = 0 := he7 4
      have hz56 : D 5 6 = 0 := he7 5
      let c0 : Fin 3 → ℝ := vec3 (D 3 4) (D 3 5) (D 4 5)
      refine ⟨c0, ?_, ?_⟩
      · dsimp only
        rw [so3Param_eq_g2Param]
        refine hDp.trans (congr_arg g2Param ?_)
        funext k; fin_cases k <;>
          simp only [g2Coords, c0, vec3, vec14, hz13, hz14, hz15, hz16,
            hz23, hz24, hz25, hz26, hz36, hz46, hz56]
      · intro c hc
        have hEq : so3Param c = D := hc.symm
        funext k; fin_cases k
        · exact congr_fun (congr_fun hEq 3) 4
        · exact congr_fun (congr_fun hEq 3) 5
        · exact congr_fun (congr_fun hEq 4) 5
    · rintro ⟨c, rfl, _⟩
      refine ⟨by rw [so3Param_eq_g2Param]; exact isOctDeriv_g2Param _, ?_, ?_⟩
      · intro i j hi hj
        refine fin7_cases (P := fun i => ∀ j, 3 ≤ i.val → j.val < 3 → so3Param c i j = 0)
            ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hi hj <;>
          refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          (intro hi' hj'; first | omega | rfl)
      · intro i; fin_cases i <;> rfl
  exact ⟨hg2, hsu3, hsu3_props, hso4, hsu2_comm, hsu2_brackets, hso3⟩

/-! ### Part 7: Stochastic `J₃(𝕆)` Born-Martingale Instrument, Left-Commutant Collapse &
`Spin(8)` Octonionic Hopf Characteristic Classes (`[LEAN-GAP-8]`, `[MAJOR-4]`, `[MAJOR-7]`) -/

/-- Exact diagonal quadratic Jordan representation `U_{diag(a₁,a₂,a₃)}(X)` on all 27 coordinates
of `J₃(𝕆)`. -/
private lemma jQuadRep_diag (a1 a2 a3 : ℝ) (X : J3Oct) :
    jQuadRep (⟨a1, a2, a3, 0, 0, 0⟩ : J3Oct) X =
      ⟨a1 ^ 2 * X.d1, a2 ^ 2 * X.d2, a3 ^ 2 * X.d3,
        (a2 * a3) • X.x1, (a3 * a1) • X.x2, (a1 * a2) • X.x3⟩ := by
  have hmul0 : ∀ a : Oct, (0 : Oct) * a = 0 := fun a => by ext <;> simp
  have h0mul : ∀ a : Oct, a * (0 : Oct) = 0 := fun a => by ext <;> simp
  have hcz : octConj (0 : Oct) = 0 := by ext <;> simp
  have hdzl : ∀ a : Oct, octDot 0 a = 0 := fun a => by simp [octDot]
  have hns0 : Oct.normSq (0 : Oct) = 0 := by simp [Oct.normSq]
  have hdiag_jSq : J3Oct.jSq ⟨a1, a2, a3, 0, 0, 0⟩ = ⟨a1 ^ 2, a2 ^ 2, a3 ^ 2, 0, 0, 0⟩ := by
    apply J3Oct.ext
    · simp only [J3Oct.jSq, hns0, add_zero]
    · simp only [J3Oct.jSq, hns0, add_zero]
    · simp only [J3Oct.jSq, hns0, add_zero]
    · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
    · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
    · simp only [J3Oct.jSq, hmul0, hcz, smul_zero, add_zero]
  have hdiag_jMul : ∀ (b1 b2 b3 : ℝ) (Y : J3Oct),
      J3Oct.jMul ⟨b1, b2, b3, 0, 0, 0⟩ Y =
        ⟨b1 * Y.d1, b2 * Y.d2, b3 * Y.d3,
          ((b2 + b3) / 2) • Y.x1, ((b3 + b1) / 2) • Y.x2, ((b1 + b2) / 2) • Y.x3⟩ := by
    intro b1 b2 b3 Y
    apply J3Oct.ext
    · simp only [J3Oct.jMul, hdzl, add_zero]
    · simp only [J3Oct.jMul, hdzl, add_zero]
    · simp only [J3Oct.jMul, hdzl, add_zero]
    · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
    · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
    · simp only [J3Oct.jMul, hmul0, h0mul, hcz, smul_zero, add_zero]; module
  rw [jQuadRep, hdiag_jSq, hdiag_jMul, hdiag_jMul, hdiag_jMul]
  apply J3Oct.ext
  · change 2 * (a1 * (a1 * X.d1)) - a1 ^ 2 * X.d1 = a1 ^ 2 * X.d1; ring
  · change 2 * (a2 * (a2 * X.d2)) - a2 ^ 2 * X.d2 = a2 ^ 2 * X.d2; ring
  · change 2 * (a3 * (a3 * X.d3)) - a3 ^ 2 * X.d3 = a3 ^ 2 * X.d3; ring
  · change (2 : ℝ) • (((a2 + a3) / 2) • (((a2 + a3) / 2) • X.x1)) -
        ((a2 ^ 2 + a3 ^ 2) / 2) • X.x1 = (a2 * a3) • X.x1; module
  · change (2 : ℝ) • (((a3 + a1) / 2) • (((a3 + a1) / 2) • X.x2)) -
        ((a3 ^ 2 + a1 ^ 2) / 2) • X.x2 = (a3 * a1) • X.x2; module
  · change (2 : ℝ) • (((a1 + a2) / 2) • (((a1 + a2) / 2) • X.x3)) -
        ((a1 ^ 2 + a2 ^ 2) / 2) • X.x3 = (a1 * a2) • X.x3; module

/-- Exact Freudenthal cubic determinant scaling under diagonal `U_A`:
`det(U_{diag(a₁,a₂,a₃)}(X)) = (a₁ a₂ a₃)² det(X)` for ALL 27 variables of `X ∈ J₃(𝕆)`. -/
private lemma freudDet_jQuadRep_diag (a1 a2 a3 : ℝ) (X : J3Oct) :
    J3Oct.freudDet (jQuadRep (⟨a1, a2, a3, 0, 0, 0⟩ : J3Oct) X) =
      (a1 * a2 * a3) ^ 2 * J3Oct.freudDet X := by
  rw [jQuadRep_diag]
  have hns : ∀ (r : ℝ) (x : Oct), Oct.normSq (r • x) = r ^ 2 * Oct.normSq x := by
    intro r x; unfold Oct.normSq; simp; ring
  have hmul_smul : ∀ (r s t : ℝ) (x y z : Oct),
      (((r • x) * (s • y)) * (t • z)).c0 = (r * s * t) * ((x * y) * z).c0 := by
    intro r s t x y z; simp; ring
  simp only [J3Oct.freudDet, hns, hmul_smul]
  ring

/-- Trace-calibrated stochastic Jordan Kraus element
`A_+ = [2 cosh(2λ)]^{-1/2} diag(e^{+λ}, e^{-λ}, √(cosh(2λ))) ∈ J₃(𝕆)`. -/
noncomputable def j3oStochAPlus (lam : ℝ) : J3Oct :=
  let s := Real.sqrt (2 * Real.cosh (2 * lam))
  ⟨Real.exp lam / s, Real.exp (-lam) / s, Real.sqrt (Real.cosh (2 * lam)) / s, 0, 0, 0⟩

/-- Trace-calibrated stochastic Jordan Kraus element
`A_- = [2 cosh(2λ)]^{-1/2} diag(e^{-λ}, e^{+λ}, √(cosh(2λ))) ∈ J₃(𝕆)`. -/
noncomputable def j3oStochAMinus (lam : ℝ) : J3Oct :=
  let s := Real.sqrt (2 * Real.cosh (2 * lam))
  ⟨Real.exp (-lam) / s, Real.exp lam / s, Real.sqrt (Real.cosh (2 * lam)) / s, 0, 0, 0⟩

/-- **Stochastic `J₃(𝕆)` Born-Martingale Quadratic Jordan Instrument (`thm:7d_foundations_audit`(iii),
`[LEAN-GAP-8]`, `[MAJOR-4]`)**:
Explicitly evaluates `U_{A_+}(X)` and `U_{A_-}(X)` via `jQuadRep` on ALL 27 real coordinates of
`X ∈ J₃(𝕆)` for arbitrary `λ ∈ ℝ`:
1. **Exact probability normalization**: `q_+ + q_- = tr(X)` (hence `q_+ + q_- = 1` when `tr(X) = 1`);
2. **Exact zero Gisin signaling (`E[ξ_i'] = ξ_i`)**: the ensemble average
   `X_avg = U_{A_+}(X) + U_{A_-}(X)` preserves all three diagonal Born probabilities identically:
   `X_avg.d1 = X.d1 ∧ X_avg.d2 = X.d2 ∧ X_avg.d3 = X.d3`;
3. **Exact off-diagonal decoherence damping**:
   - `X_avg.x3 = (1 / cosh(2λ)) • X.x3`,
   - `X_avg.x1 = (cosh λ / √(cosh(2λ))) • X.x1`,
   - `X_avg.x2 = (cosh λ / √(cosh(2λ))) • X.x2`;
4. **Exact homothetic Freudenthal determinant factor (confirming `U_{A_±} ∈ ℝ⁺ × E_{6(-26)}`,
   NOT `E_{6(-26)}`)**:
   `(d₁± d₂± d₃±)² = 1 / (8 cosh²(2λ))` and `det(U_{A_±}(X)) = (1 / (8 cosh²(2λ))) det(X)` across
   all 27 coordinates of `X`! -/
theorem stochastic_j3o_born_martingale_instrument (lam : ℝ) (X : J3Oct) :
    let Ap := j3oStochAPlus lam
    let Am := j3oStochAMinus lam
    let Xp := jQuadRep Ap X
    let Xm := jQuadRep Am X
    let Xavg := Xp + Xm
    let qp := J3Oct.tr Xp
    let qm := J3Oct.tr Xm
    (qp + qm = J3Oct.tr X) ∧
    (J3Oct.tr X = 1 → qp + qm = 1) ∧
    (Xavg.d1 = X.d1 ∧ Xavg.d2 = X.d2 ∧ Xavg.d3 = X.d3) ∧
    (Xavg.x3 = (1 / Real.cosh (2 * lam)) • X.x3 ∧
     Xavg.x1 = (Real.cosh lam / Real.sqrt (Real.cosh (2 * lam))) • X.x1 ∧
     Xavg.x2 = (Real.cosh lam / Real.sqrt (Real.cosh (2 * lam))) • X.x2) ∧
    ((Ap.d1 * Ap.d2 * Ap.d3) ^ 2 = 1 / (8 * Real.cosh (2 * lam) ^ 2) ∧
     (Am.d1 * Am.d2 * Am.d3) ^ 2 = 1 / (8 * Real.cosh (2 * lam) ^ 2) ∧
     J3Oct.freudDet Xp = (1 / (8 * Real.cosh (2 * lam) ^ 2)) * J3Oct.freudDet X ∧
     J3Oct.freudDet Xm = (1 / (8 * Real.cosh (2 * lam) ^ 2)) * J3Oct.freudDet X) := by
  intro Ap Am Xp Xm Xavg qp qm
  have hc2_pos : 0 < Real.cosh (2 * lam) := Real.cosh_pos (2 * lam)
  have hc2_ne : Real.cosh (2 * lam) ≠ 0 := ne_of_gt hc2_pos
  have hs_pos : 0 < Real.sqrt (2 * Real.cosh (2 * lam)) := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : Real.sqrt (2 * Real.cosh (2 * lam)) ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 = 2 * Real.cosh (2 * lam) :=
    Real.sq_sqrt (by positivity)
  have hrc2_pos : 0 < Real.sqrt (Real.cosh (2 * lam)) := Real.sqrt_pos.mpr hc2_pos
  have hrc2_ne : Real.sqrt (Real.cosh (2 * lam)) ≠ 0 := ne_of_gt hrc2_pos
  have hrc2_sq : (Real.sqrt (Real.cosh (2 * lam))) ^ 2 = Real.cosh (2 * lam) :=
    Real.sq_sqrt (le_of_lt hc2_pos)
  have he_sq_p : Real.exp lam ^ 2 = Real.exp (2 * lam) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have he_sq_m : Real.exp (-lam) ^ 2 = Real.exp (-(2 * lam)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have he_prod : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcosh2_def : Real.exp (2 * lam) + Real.exp (-(2 * lam)) = 2 * Real.cosh (2 * lam) := by
    rw [Real.cosh_eq]; ring
  have hcosh1_def : Real.exp lam + Real.exp (-lam) = 2 * Real.cosh lam := by
    rw [Real.cosh_eq]; ring
  have hXp : Xp = ⟨(Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d1,
      (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d2,
      (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d3,
      ((Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x1,
      ((Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x2,
      ((Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x3⟩ :=
    jQuadRep_diag _ _ _ X
  have hXm : Xm = ⟨(Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d1,
      (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d2,
      (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 * X.d3,
      ((Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x1,
      ((Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x2,
      ((Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
        (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam)))) • X.x3⟩ :=
    jQuadRep_diag _ _ _ X
  have hd1_sum :
      (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 +
      (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 = 1 := by
    rw [div_pow, div_pow, hs_sq, he_sq_p, he_sq_m, ← add_div, hcosh2_def,
      div_self (by positivity)]
  have hd3_sum :
      (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 +
      (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 = 1 := by
    rw [div_pow, hs_sq, hrc2_sq]
    field_simp [hc2_ne]; ring
  have hd_eq : Xavg.d1 = X.d1 ∧ Xavg.d2 = X.d2 ∧ Xavg.d3 = X.d3 := by
    refine ⟨?_, ?_, ?_⟩
    · change Xp.d1 + Xm.d1 = X.d1
      rw [hXp, hXm]; dsimp only
      linear_combination X.d1 * hd1_sum
    · change Xp.d2 + Xm.d2 = X.d2
      rw [hXp, hXm]; dsimp only
      linear_combination X.d2 * hd1_sum
    · change Xp.d3 + Xm.d3 = X.d3
      rw [hXp, hXm]; dsimp only
      linear_combination X.d3 * hd3_sum
  have htr_sum : qp + qm = J3Oct.tr X := by
    have h1 : qp + qm = Xavg.d1 + Xavg.d2 + Xavg.d3 := by
      dsimp only [qp, qm, J3Oct.tr]
      change (Xp.d1 + Xp.d2 + Xp.d3) + (Xm.d1 + Xm.d2 + Xm.d3) =
        (Xp.d1 + Xm.d1) + (Xp.d2 + Xm.d2) + (Xp.d3 + Xm.d3)
      ring
    rw [h1, hd_eq.1, hd_eq.2.1, hd_eq.2.2]; rfl
  have hx_damp :
      Xavg.x3 = (1 / Real.cosh (2 * lam)) • X.x3 ∧
      Xavg.x1 = (Real.cosh lam / Real.sqrt (Real.cosh (2 * lam))) • X.x1 ∧
      Xavg.x2 = (Real.cosh lam / Real.sqrt (Real.cosh (2 * lam))) • X.x2 := by
    have hc3 :
        (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) +
        (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) =
        1 / Real.cosh (2 * lam) := by
      have hterm :
          (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
            (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) =
          1 / (2 * Real.cosh (2 * lam)) := by
        rw [div_mul_div_comm, he_prod, ← sq, hs_sq]
      rw [hterm, mul_comm (Real.exp (-lam) / _), hterm]
      field_simp [hc2_ne]; ring
    have hc12 :
        (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) +
        (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) =
        Real.cosh lam / Real.sqrt (Real.cosh (2 * lam)) := by
      have hcomb :
          (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
            (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) +
          (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
            (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) =
          (Real.exp lam + Real.exp (-lam)) * Real.sqrt (Real.cosh (2 * lam)) /
            (Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2 := by
        field_simp [hs_ne]; ring
      rw [hcomb, hcosh1_def, hs_sq]
      field_simp [hc2_ne, hrc2_ne]
      nlinarith [hrc2_sq]
    refine ⟨?_, ?_, ?_⟩
    · change Xp.x3 + Xm.x3 = _
      rw [hXp, hXm]; dsimp only
      rw [← add_smul, hc3]
    · change Xp.x1 + Xm.x1 = _
      rw [hXp, hXm]; dsimp only
      rw [← add_smul, hc12]
    · change Xp.x2 + Xm.x2 = _
      rw [hXp, hXm]; dsimp only
      rw [← add_smul]
      have hc2' :
          (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) *
            (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) +
          (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) *
            (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) =
          Real.cosh lam / Real.sqrt (Real.cosh (2 * lam)) := by
        linear_combination hc12
      rw [hc2']
  have hdet_fac_p : (Ap.d1 * Ap.d2 * Ap.d3) ^ 2 = 1 / (8 * Real.cosh (2 * lam) ^ 2) := by
    dsimp only [Ap, j3oStochAPlus]
    have hprod :
        (Real.exp lam / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.exp (-lam) / Real.sqrt (2 * Real.cosh (2 * lam))) *
          (Real.sqrt (Real.cosh (2 * lam)) / Real.sqrt (2 * Real.cosh (2 * lam))) =
        Real.sqrt (Real.cosh (2 * lam)) / (Real.sqrt (2 * Real.cosh (2 * lam))) ^ 3 := by
      have : Real.exp lam * Real.exp (-lam) = 1 := he_prod
      field_simp [hs_ne]
      rw [this]
    rw [hprod, div_pow, hrc2_sq, show (Real.sqrt (2 * Real.cosh (2 * lam)) ^ 3) ^ 2 =
        ((Real.sqrt (2 * Real.cosh (2 * lam))) ^ 2) ^ 3 by ring, hs_sq]
    field_simp [hc2_ne]; ring
  have hdet_fac_m : (Am.d1 * Am.d2 * Am.d3) ^ 2 = 1 / (8 * Real.cosh (2 * lam) ^ 2) := by
    have hEq : Am.d1 * Am.d2 * Am.d3 = Ap.d1 * Ap.d2 * Ap.d3 := by
      dsimp only [Ap, Am, j3oStochAPlus, j3oStochAMinus]; ring
    rw [hEq, hdet_fac_p]
  have hdet_Xp : J3Oct.freudDet Xp = (1 / (8 * Real.cosh (2 * lam) ^ 2)) * J3Oct.freudDet X := by
    dsimp only [Xp, Ap, j3oStochAPlus]
    rw [freudDet_jQuadRep_diag]
    exact congr_arg (· * J3Oct.freudDet X) hdet_fac_p
  have hdet_Xm : J3Oct.freudDet Xm = (1 / (8 * Real.cosh (2 * lam) ^ 2)) * J3Oct.freudDet X := by
    dsimp only [Xm, Am, j3oStochAMinus]
    rw [freudDet_jQuadRep_diag]
    exact congr_arg (· * J3Oct.freudDet X) hdet_fac_m
  exact ⟨htr_sum, fun h => by rw [htr_sum, h], hd_eq, hx_damp, hdet_fac_p, hdet_fac_m, hdet_Xp, hdet_Xm⟩

/-- **Octonionic Left-Multiplication Commutant Collapse (`[LEAN-GAP-8]`, `thm:internal_tensor_boundary`)**:
Any `ℝ`-linear endomorphism `T : 𝕆 →ₗ[ℝ] 𝕆` commuting with all 7 imaginary octonion left
multiplications `L_{e_a}` (`a = 1..7`) collapses to a pure real scalar multiple of the identity:
`T(x) = (T 1).c0 • x` for every `x : Oct`!
(Contrast with associative `ℍ`, whose left-multiplication commutant is the full right action `R_ℍ ≅ ℍ`.) -/
theorem oct_left_commutant_collapse
    (T : Oct →ₗ[ℝ] Oct)
    (hcomm : ∀ (a : Fin 7) (x : Oct), T (Oct.oBasis a.succ * x) = Oct.oBasis a.succ * T x) :
    ∀ x : Oct, T x = (T 1).c0 • x := by
  let u : Oct := T 1
  have hT_basis : ∀ a : Fin 7, T (Oct.oBasis a.succ) = Oct.oBasis a.succ * u := by
    intro a
    have h := hcomm a 1
    have hmul1 : Oct.oBasis a.succ * (1 : Oct) = Oct.oBasis a.succ := by
      fin_cases a <;> ext <;> simp [Oct.oBasis, Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7]
    simpa only [hmul1] using h
  have hT1 : T Oct.oe1 = Oct.oe1 * u := hT_basis 0
  have hT2 : T Oct.oe2 = Oct.oe2 * u := hT_basis 1
  have hT3 : T Oct.oe3 = Oct.oe3 * u := hT_basis 2
  have hT4 : T Oct.oe4 = Oct.oe4 * u := hT_basis 3
  have hT5 : T Oct.oe5 = Oct.oe5 * u := hT_basis 4
  have hT6 : T Oct.oe6 = Oct.oe6 * u := hT_basis 5
  have hT7 : T Oct.oe7 = Oct.oe7 * u := hT_basis 6
  have h12 : Oct.oe1 * (Oct.oe2 * u) = (Oct.oe1 * Oct.oe2) * u := by
    have hmul : Oct.oe1 * Oct.oe2 = Oct.oe3 := by ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3]
    calc Oct.oe1 * (Oct.oe2 * u) = Oct.oe1 * T Oct.oe2 := by rw [hT2]
      _ = T (Oct.oe1 * Oct.oe2) := (hcomm 0 Oct.oe2).symm
      _ = T Oct.oe3 := by rw [hmul]
      _ = Oct.oe3 * u := hT3
      _ = (Oct.oe1 * Oct.oe2) * u := by rw [hmul]
  have h14 : Oct.oe1 * (Oct.oe4 * u) = (Oct.oe1 * Oct.oe4) * u := by
    have hmul : Oct.oe1 * Oct.oe4 = Oct.oe5 := by ext <;> simp [Oct.oe1, Oct.oe4, Oct.oe5]
    calc Oct.oe1 * (Oct.oe4 * u) = Oct.oe1 * T Oct.oe4 := by rw [hT4]
      _ = T (Oct.oe1 * Oct.oe4) := (hcomm 0 Oct.oe4).symm
      _ = T Oct.oe5 := by rw [hmul]
      _ = Oct.oe5 * u := hT5
      _ = (Oct.oe1 * Oct.oe4) * u := by rw [hmul]
  have h24 : Oct.oe2 * (Oct.oe4 * u) = (Oct.oe2 * Oct.oe4) * u := by
    have hmul : Oct.oe2 * Oct.oe4 = Oct.oe6 := by ext <;> simp [Oct.oe2, Oct.oe4, Oct.oe6]
    calc Oct.oe2 * (Oct.oe4 * u) = Oct.oe2 * T Oct.oe4 := by rw [hT4]
      _ = T (Oct.oe2 * Oct.oe4) := (hcomm 1 Oct.oe4).symm
      _ = T Oct.oe6 := by rw [hmul]
      _ = Oct.oe6 * u := hT6
      _ = (Oct.oe2 * Oct.oe4) * u := by rw [hmul]
  have hu4 : u.c4 = 0 := by have h := congr_arg Oct.c7 h12; simp [Oct.oe1, Oct.oe2] at h; linarith
  have hu5 : u.c5 = 0 := by have h := congr_arg Oct.c6 h12; simp [Oct.oe1, Oct.oe2] at h; linarith
  have hu6 : u.c6 = 0 := by have h := congr_arg Oct.c5 h12; simp [Oct.oe1, Oct.oe2] at h; linarith
  have hu7 : u.c7 = 0 := by have h := congr_arg Oct.c4 h12; simp [Oct.oe1, Oct.oe2] at h; linarith
  have hu2 : u.c2 = 0 := by have h := congr_arg Oct.c7 h14; simp [Oct.oe1, Oct.oe4] at h; linarith
  have hu3 : u.c3 = 0 := by have h := congr_arg Oct.c6 h14; simp [Oct.oe1, Oct.oe4] at h; linarith
  have hu1 : u.c1 = 0 := by have h := congr_arg Oct.c7 h24; simp [Oct.oe2, Oct.oe4] at h; linarith
  have hu_eq : u = u.c0 • (1 : Oct) := by
    ext <;> simp [hu1, hu2, hu3, hu4, hu5, hu6, hu7]
  have hmul_u : ∀ v : Oct, v * u = u.c0 • v := by
    intro v; rw [hu_eq]; ext <;> simp <;> ring
  intro x
  have hx_decomp :
      x = x.c0 • (1 : Oct) + x.c1 • Oct.oe1 + x.c2 • Oct.oe2 + x.c3 • Oct.oe3 +
          x.c4 • Oct.oe4 + x.c5 • Oct.oe5 + x.c6 • Oct.oe6 + x.c7 • Oct.oe7 := by
    ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7]
  conv_lhs => rw [hx_decomp]
  simp only [map_add, map_smul, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hmul_u]
  rw [show T 1 = u from rfl, hu_eq]
  ext <;> simp [Oct.oe1, Oct.oe2, Oct.oe3, Oct.oe4, Oct.oe5, Oct.oe6, Oct.oe7] <;> ring

/-- **Exact `Spin(8)` Octonionic Hopf Bundle Characteristic Classes (`thm:g2_stabilizer_chain`(iii),
`[LEAN-GAP-8]`, `[MAJOR-7]`)**:
Over ANY commutative `ℚ`-algebra `R` (applying identically to the rational cohomology ring
`H*(S⁸; ℚ)` and non-vacuously to `ℂ`), let `x₁, x₂, x₃, x₄ ∈ R` be the Borel–Hirzebruch roots of
the vector representation `8_v` (`p₁(8_v) = ∑ x_i²`, `p₂(8_v) = ∑_{i<j} x_i² x_j²`,
`e(8_v) = x₁ x₂ x₃ x₄`), with positive half-spinor weights `8_s` (`(±x₁ ± x₂ ± x₃ ± x₄)/2`,
even minus signs) and negative half-spinor weights `8_c` (odd minus signs):
1. Universal triality characteristic-class identities (for ALL `x₁, x₂, x₃, x₄ ∈ R`):
   - `p₁(8_s) = p₁(8_v)` and `p₁(8_c) = p₁(8_v)`;
   - `p₂(8_s) = (3/8) p₁(8_v)² - (1/2) p₂(8_v) - 3 e(8_v)`;
   - `e(8_s) = (1/16) p₁(8_v)² - (1/4) p₂(8_v) + (1/2) e(8_v)`;
   - `ch₄(8_s) = (1/48) p₁(8_v)² + (1/12) p₂(8_v) + (1/2) e(8_v)`;
   - `p₂(8_c) = (3/8) p₁(8_v)² - (1/2) p₂(8_v) + 3 e(8_v)`;
   - `e(8_c) = -(1/16) p₁(8_v)² + (1/4) p₂(8_v) + (1/2) e(8_v)`;
   - `ch₄(8_c) = (1/48) p₁(8_v)² + (1/12) p₂(8_v) - (1/2) e(8_v)`;
2. Specializing to the octonionic Hopf bundle over `S⁸ = Spin(9)/Spin(8)` (`p₁(TS⁸) = 0`,
   `p₂(TS⁸) = 0`, `e(TS⁸) = 2 d`):
   - `e(8_s) = +d`, `p₂(8_s) = -6 d`, `ch₄(8_s) = +d`;
   - `e(8_c) = +d`, `p₂(8_c) = +6 d`, `ch₄(8_c) = -d`;
3. Explicit non-vacuousness witness in `ℂ` with `p₁(8_v) = 0`, `p₂(8_v) = 0`, and `e(8_v) ≠ 0`! -/
theorem spin8_hopf_characteristic_classes :
    (∀ {R : Type*} [CommRing R] [Algebra ℚ R] (x1 x2 x3 x4 d : R),
      let half : R := algebraMap ℚ R (1 / 2)
      let inv12 : R := algebraMap ℚ R (1 / 12)
      let p1v : R := x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
      let p2v : R := x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x1 ^ 2 * x4 ^ 2 +
                     x2 ^ 2 * x3 ^ 2 + x2 ^ 2 * x4 ^ 2 + x3 ^ 2 * x4 ^ 2
      let ev : R := x1 * x2 * x3 * x4
      let w1 : R := half * (x1 + x2 + x3 + x4)
      let w2 : R := half * (x1 + x2 - x3 - x4)
      let w3 : R := half * (x1 - x2 + x3 - x4)
      let w4 : R := half * (x1 - x2 - x3 + x4)
      -- Fiber orientation choice for 8_c: pure O(8) reflection x4 ↦ -x4 gives
      -- u4' = (x1 - x2 - x3 - x4)/2 with e(8_c)|_{+x1} = (1/16)p1² - (1/4)p2 - (1/2)e -> -d on S⁸;
      -- negating the single real pair u4 = -u4' = (-x1 + x2 + x3 + x4)/2 reverses the fiber
      -- orientation so that pf > 0 on S⁸ (ec = -(1/16)p1² + (1/4)p2 + (1/2)e -> +d on S⁸).
      let u1 : R := half * (x1 + x2 + x3 - x4)
      let u2 : R := half * (x1 + x2 - x3 + x4)
      let u3 : R := half * (x1 - x2 + x3 + x4)
      let u4 : R := half * (-x1 + x2 + x3 + x4)
      let p1s : R := w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2
      let p2s : R := w1 ^ 2 * w2 ^ 2 + w1 ^ 2 * w3 ^ 2 + w1 ^ 2 * w4 ^ 2 +
                     w2 ^ 2 * w3 ^ 2 + w2 ^ 2 * w4 ^ 2 + w3 ^ 2 * w4 ^ 2
      let es : R := w1 * w2 * w3 * w4
      let ch4s : R := inv12 * (w1 ^ 4 + w2 ^ 4 + w3 ^ 4 + w4 ^ 4)
      let p1c : R := u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2
      let p2c : R := u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * u3 ^ 2 + u1 ^ 2 * u4 ^ 2 +
                     u2 ^ 2 * u3 ^ 2 + u2 ^ 2 * u4 ^ 2 + u3 ^ 2 * u4 ^ 2
      let ec : R := u1 * u2 * u3 * u4
      let ch4c : R := inv12 * (u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4)
      (p1s = p1v ∧ p1c = p1v) ∧
      (p2s = algebraMap ℚ R (3 / 8) * p1v ^ 2 - algebraMap ℚ R (1 / 2) * p2v - 3 * ev) ∧
      (es = algebraMap ℚ R (1 / 16) * p1v ^ 2 - algebraMap ℚ R (1 / 4) * p2v +
            algebraMap ℚ R (1 / 2) * ev) ∧
      (ch4s = algebraMap ℚ R (1 / 48) * p1v ^ 2 + algebraMap ℚ R (1 / 12) * p2v +
            algebraMap ℚ R (1 / 2) * ev) ∧
      (p2c = algebraMap ℚ R (3 / 8) * p1v ^ 2 - algebraMap ℚ R (1 / 2) * p2v + 3 * ev) ∧
      (ec = -(algebraMap ℚ R (1 / 16) * p1v ^ 2) + algebraMap ℚ R (1 / 4) * p2v +
            algebraMap ℚ R (1 / 2) * ev) ∧
      (ch4c = algebraMap ℚ R (1 / 48) * p1v ^ 2 + algebraMap ℚ R (1 / 12) * p2v -
            algebraMap ℚ R (1 / 2) * ev) ∧
      (p1v = 0 → p2v = 0 → ev = 2 * d →
        p1s = 0 ∧ es = d ∧ p2s = -(6 * d) ∧ ch4s = d ∧
        p1c = 0 ∧ ec = d ∧ p2c = 6 * d ∧ ch4c = -d)) ∧
    (∃ x1 x2 x3 x4 : ℂ,
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 0 ∧
      x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x1 ^ 2 * x4 ^ 2 +
        x2 ^ 2 * x3 ^ 2 + x2 ^ 2 * x4 ^ 2 + x3 ^ 2 * x4 ^ 2 = 0 ∧
      x1 * x2 * x3 * x4 ≠ 0) := by
  constructor
  · intro R _ _ x1 x2 x3 x4 d half inv12 p1v p2v ev w1 w2 w3 w4 u1 u2 u3 u4 p1s p2s es ch4s p1c p2c ec ch4c
    let q48 : R := algebraMap ℚ R (1 / 48)
    have h48_one : (48 : R) * q48 = 1 := by
      have h : algebraMap ℚ R ((48 : ℚ) * (1 / 48)) = algebraMap ℚ R 1 := by norm_num
      rw [map_mul, map_ofNat, map_one] at h
      exact h
    have hq_half : half = 24 * q48 := by
      have h : algebraMap ℚ R (1 / 2 : ℚ) = algebraMap ℚ R (24 * (1 / 48 : ℚ)) := by norm_num
      rw [map_mul, map_ofNat] at h; exact h
    have hq_inv12 : inv12 = 4 * q48 := by
      have h : algebraMap ℚ R (1 / 12 : ℚ) = algebraMap ℚ R (4 * (1 / 48 : ℚ)) := by norm_num
      rw [map_mul, map_ofNat] at h; exact h
    have hq_38 : algebraMap ℚ R (3 / 8) = 18 * q48 := by
      have h : algebraMap ℚ R (3 / 8 : ℚ) = algebraMap ℚ R (18 * (1 / 48 : ℚ)) := by norm_num
      rw [map_mul, map_ofNat] at h; exact h
    have hq_116 : algebraMap ℚ R (1 / 16) = 3 * q48 := by
      have h : algebraMap ℚ R (1 / 16 : ℚ) = algebraMap ℚ R (3 * (1 / 48 : ℚ)) := by norm_num
      rw [map_mul, map_ofNat] at h; exact h
    have hq_14 : algebraMap ℚ R (1 / 4) = 12 * q48 := by
      have h : algebraMap ℚ R (1 / 4 : ℚ) = algebraMap ℚ R (12 * (1 / 48 : ℚ)) := by norm_num
      rw [map_mul, map_ofNat] at h; exact h
    have h2 : (2 : R) * half = 1 := by linear_combination 2 * hq_half + h48_one
    have h4 : (4 : R) * half ^ 2 = 1 := by linear_combination (2 * half + 1) * h2
    have h16 : (16 : R) * half ^ 4 = 1 := by linear_combination (4 * half ^ 2 + 1) * h4
    have h12 : (12 : R) * inv12 = 1 := by linear_combination 12 * hq_inv12 + h48_one
    have hcancel : ∀ a b : R, (192 : R) * a = (192 : R) * b → a = b := by
      intro a b hab
      have h192 : (half ^ 2 * q48) * (192 : R) = 1 := by
        rw [show (half ^ 2 * q48) * (192 : R) = (4 * half ^ 2) * (48 * q48) by ring,
          h4, h48_one, one_mul]
      calc a = ((half ^ 2 * q48) * 192) * a := by rw [h192, one_mul]
        _ = (half ^ 2 * q48) * (192 * a) := by ring
        _ = (half ^ 2 * q48) * (192 * b) := by rw [hab]
        _ = ((half ^ 2 * q48) * 192) * b := by ring
        _ = b := by rw [h192, one_mul]
    have hp1s : p1s = p1v := by
      have h : p1s = (4 * half ^ 2) * p1v := by
        simp only [p1s, p1v, w1, w2, w3, w4]; ring
      rw [h, h4, one_mul]
    have hp1c : p1c = p1v := by
      have h : p1c = (4 * half ^ 2) * p1v := by
        simp only [p1c, p1v, u1, u2, u3, u4]; ring
      rw [h, h4, one_mul]
    have hp2s : p2s = algebraMap ℚ R (3 / 8) * p1v ^ 2 - algebraMap ℚ R (1 / 2) * p2v - 3 * ev := by
      apply hcancel
      rw [hq_38, show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * p2s = (16 * half ^ 4) * (72 * p1v ^ 2 - 96 * p2v - 576 * ev) := by
        simp only [p2s, p1v, p2v, ev, w1, w2, w3, w4]; ring
      rw [h1, h16, one_mul]
      linear_combination -(72 * p1v ^ 2 - 96 * p2v) * h48_one
    have hes : es = algebraMap ℚ R (1 / 16) * p1v ^ 2 - algebraMap ℚ R (1 / 4) * p2v +
        algebraMap ℚ R (1 / 2) * ev := by
      apply hcancel
      rw [hq_116, hq_14, show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * es = (16 * half ^ 4) * (12 * p1v ^ 2 - 48 * p2v + 96 * ev) := by
        simp only [es, p1v, p2v, ev, w1, w2, w3, w4]; ring
      rw [h1, h16, one_mul]
      linear_combination -(12 * p1v ^ 2 - 48 * p2v + 96 * ev) * h48_one
    have hch4s : ch4s = algebraMap ℚ R (1 / 48) * p1v ^ 2 + algebraMap ℚ R (1 / 12) * p2v +
        algebraMap ℚ R (1 / 2) * ev := by
      apply hcancel
      rw [show algebraMap ℚ R (1 / 48) = q48 from rfl,
          show algebraMap ℚ R (1 / 12) = inv12 from rfl, hq_inv12,
          show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * ch4s = (12 * inv12) * ((16 * half ^ 4) * (4 * p1v ^ 2 + 16 * p2v + 96 * ev)) := by
        simp only [ch4s, p1v, p2v, ev, w1, w2, w3, w4]; ring
      rw [h1, h12, h16, one_mul, one_mul]
      linear_combination -(4 * p1v ^ 2 + 16 * p2v + 96 * ev) * h48_one
    have hp2c : p2c = algebraMap ℚ R (3 / 8) * p1v ^ 2 - algebraMap ℚ R (1 / 2) * p2v + 3 * ev := by
      apply hcancel
      rw [hq_38, show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * p2c = (16 * half ^ 4) * (72 * p1v ^ 2 - 96 * p2v + 576 * ev) := by
        simp only [p2c, p1v, p2v, ev, u1, u2, u3, u4]; ring
      rw [h1, h16, one_mul]
      linear_combination -(72 * p1v ^ 2 - 96 * p2v) * h48_one
    have hec : ec = -(algebraMap ℚ R (1 / 16) * p1v ^ 2) + algebraMap ℚ R (1 / 4) * p2v +
        algebraMap ℚ R (1 / 2) * ev := by
      apply hcancel
      rw [hq_116, hq_14, show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * ec = (16 * half ^ 4) * (-12 * p1v ^ 2 + 48 * p2v + 96 * ev) := by
        simp only [ec, p1v, p2v, ev, u1, u2, u3, u4]; ring
      rw [h1, h16, one_mul]
      linear_combination -(-12 * p1v ^ 2 + 48 * p2v + 96 * ev) * h48_one
    have hch4c : ch4c = algebraMap ℚ R (1 / 48) * p1v ^ 2 + algebraMap ℚ R (1 / 12) * p2v -
        algebraMap ℚ R (1 / 2) * ev := by
      apply hcancel
      rw [show algebraMap ℚ R (1 / 48) = q48 from rfl,
          show algebraMap ℚ R (1 / 12) = inv12 from rfl, hq_inv12,
          show algebraMap ℚ R (1 / 2) = half from rfl, hq_half]
      have h1 : 192 * ch4c = (12 * inv12) * ((16 * half ^ 4) * (4 * p1v ^ 2 + 16 * p2v - 96 * ev)) := by
        simp only [ch4c, p1v, p2v, ev, u1, u2, u3, u4]; ring
      rw [h1, h12, h16, one_mul, one_mul]
      linear_combination -(4 * p1v ^ 2 + 16 * p2v - 96 * ev) * h48_one
    refine ⟨⟨hp1s, hp1c⟩, hp2s, hes, hch4s, hp2c, hec, hch4c, ?_⟩
    intro hp1_0 hp2_0 hev_2d
    have hhalf2d : algebraMap ℚ R (1 / 2) * (2 * d) = d := by
      change half * (2 * d) = d; linear_combination d * h2
    refine ⟨by rw [hp1s, hp1_0], ?_, ?_, ?_, by rw [hp1c, hp1_0], ?_, ?_, ?_⟩
    · rw [hes, hp1_0, hp2_0, hev_2d, hhalf2d]; ring
    · rw [hp2s, hp1_0, hp2_0, hev_2d]; ring
    · rw [hch4s, hp1_0, hp2_0, hev_2d, hhalf2d]; ring
    · rw [hec, hp1_0, hp2_0, hev_2d, hhalf2d]; ring
    · rw [hp2c, hp1_0, hp2_0, hev_2d]; ring
    · rw [hch4c, hp1_0, hp2_0, hev_2d, hhalf2d]; ring
  · -- Non-vacuousness witness in `ℂ`: `x₁=1, x₂=i, x₃=(1+i)/√2, x₄=(-1+i)/√2` (`x_k² ∈ {1,-1,i,-i}`).
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    have hs2_sq : s2 ^ 2 = 2 := by
      dsimp only [s2]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hs2_ne : s2 ≠ 0 := by
      intro h; rw [h] at hs2_sq; norm_num at hs2_sq
    refine ⟨1, Complex.I, (1 + Complex.I) / s2, (-1 + Complex.I) / s2, ?_, ?_, ?_⟩
    · have h3 : ((1 + Complex.I) / s2) ^ 2 = Complex.I := by
        rw [div_pow, hs2_sq]
        have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
        rw [hnum]; ring
      have h4 : ((-1 + Complex.I) / s2) ^ 2 = -Complex.I := by
        rw [div_pow, hs2_sq]
        have hnum : (-1 + Complex.I) ^ 2 = -(2 * Complex.I) := by linear_combination Complex.I_sq
        rw [hnum]; ring
      rw [h3, h4, one_pow, Complex.I_sq]; ring
    · have h3 : ((1 + Complex.I) / s2) ^ 2 = Complex.I := by
        rw [div_pow, hs2_sq]
        have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
        rw [hnum]; ring
      have h4 : ((-1 + Complex.I) / s2) ^ 2 = -Complex.I := by
        rw [div_pow, hs2_sq]
        have hnum : (-1 + Complex.I) ^ 2 = -(2 * Complex.I) := by linear_combination Complex.I_sq
        rw [hnum]; ring
      rw [h3, h4, one_pow, Complex.I_sq]; linear_combination -Complex.I_sq
    · have hprod : (1 : ℂ) * Complex.I * ((1 + Complex.I) / s2) * ((-1 + Complex.I) / s2) = -Complex.I := by
        have hnum : (1 + Complex.I) * (-1 + Complex.I) = -2 := by linear_combination Complex.I_sq
        field_simp [hs2_ne]
        rw [hnum, hs2_sq]
      rw [hprod]
      exact neg_ne_zero.mpr Complex.I_ne_zero

end SGM.Particle

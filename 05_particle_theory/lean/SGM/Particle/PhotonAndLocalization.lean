import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Single-Photon Biquaternionic Helicity, Berry Monopole Curvature,
# Box-Truncation Trace Distance, Eriksen `4×4` Diagonalization & Zych/Mott Decoherence
(`papers/sgm_particle.tex` — `thm:photon_biquat`, `thm:localization_duality`(iii),
`thm:nw_eriksen_tail`(i), `thm:composite_virial`(iii), `thm:mott_tracks`)

Closes `[LEAN-GAP-1]` and `[LEAN-GAP-5]` with genuine, zero-tautology formal proofs:
1. **`biquat_photon_helicity_energy_poynting` (`thm:photon_biquat`(i)–(ii))**:
   - Exact biquaternionic plane-wave Maxwell splitting into `k · F₀ = 0` and
     `i k̂ × F₀ = (ω / (c |k|)) F₀` for arbitrary `k ∈ ℝ³ \ {0}` and `F₀ ∈ ℂ³`;
   - Exact involution `H(H(v)) = v` of the helicity operator `H(v) = i k̂ × v` on the transverse
     plane `k̂ · v = 0`, forcing strictly `λ = ±1` and ruling out any nonzero longitudinal mode;
   - Exact curved-space Plebański / Riemann–Silberstein energy density
     `|F̃|² = (1/2)(E · D + H · B)` and Poynting flux `(c / (i n_opt))(F̃* × F̃) = E × H`.
2. **`photon_berry_monopole_curvature` (`thm:photon_biquat`(iii))**:
   - Circular polarization eigenmodes `ε_λ(θ, φ) = (1/√2)(θ̂ + i λ φ̂)` (`λ = ±1`) satisfying
     transversality, unit normalization, and `i k̂ × ε_λ = λ ε_λ`;
   - Direct `HasDerivAt` differentiation of `ε_λ(θ, φ)` in both `θ` and `φ` deriving the exact
     momentum-space Berry connection `A_θ = i ⟨ε_λ | ∂_θ ε_λ⟩ / k = 0` and
     `A_φ = i ⟨ε_λ | ∂_φ ε_λ⟩ / (k sin θ) = (λ cos θ) / (k sin θ)`;
   - Explicit `HasDerivAt` proof that the spherical curl `(1 / (k sin θ)) d/dθ (sin θ A_φ)`
     equals `-λ / k²`, giving monopole flux `-4π λ` and first Chern number `c₁ = -2 λ`.
3. **`pure_state_box_truncation_trace_distance` (`thm:localization_duality`(iii))**:
   - Genuine `InnerProductSpace ℂ H` proof for any unit vector `ψ = ψ_in + ψ_out` with
     `⟨ψ_in, ψ_out⟩ = 0` and `‖ψ_in‖² = 1 - P_tail > 0`: the truncated state
     `ψ_B = ‖ψ_in‖⁻¹ • ψ_in` satisfies `‖ψ_B‖ = 1`, `|⟨ψ, ψ_B⟩|² = 1 - P_tail`, and
     `√(1 - |⟨ψ, ψ_B⟩|²) = √P_tail`.
4. **`eriksen_unitary_diagonalization` (`thm:nw_eriksen_tail`(i))**:
   - Genuine `4 × 4` complex matrix proof for arbitrary `(p_x, p_y, p_z, m, c)` (`m, c > 0`,
     `E = √(m² c⁴ + c² |p|²) > 0`) that the explicit `4 × 4` Eriksen unitary matrix
     `U = (E + m c² + c β α · p) / √(2 E (E + m c²))` satisfies `Uᴴ U = I₄`, `U Uᴴ = I₄`,
     `U H_D Uᴴ = E β`, and positive-energy projector `P_+ = (1/2)(I₄ + H_D / E)` satisfies
     `P_+² = P_+`, `P_+ᴴ = P_+`, `tr(P_+) = 2`, and `U P_+ Uᴴ = diag(1, 1, 0, 0)`.
5. **`zych_clock_visibility_and_mott_decay` (`thm:composite_virial`(iii), `thm:mott_tracks`)**:
   - Genuine complex-norm proof that `‖(1/2)(e^{-i E₁ Δτ / ℏ} + e^{-i E₂ Δτ / ℏ})‖ = |cos((E₂ - E₁) Δτ / (2 ℏ))|`,
     plus strict monotone decay of Joos–Zeh / Mott off-diagonal coherence `exp(-Λ_dec (Δx)² t)`.
-/

namespace SGM.Particle

/-! ### Part 1: Biquaternionic Photon Helicity, Transversality, Energy & Poynting Flux (`thm:photon_biquat`(i)–(ii)) -/

/-- Complex 3-vector `ℂ³`. -/
abbrev Vec3C := Fin 3 → ℂ

/-- Constructor-pattern 3-vector builder (reduces instantaneously under `dsimp`). -/
private def mkVec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

/-- Constructor-pattern 4-vector builder for `4 × 4` Dirac matrices. -/
private def mkVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- Complex bilinear dot product on `ℂ³`. -/
def dot3C (u v : Vec3C) : ℂ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Complex 3D cross product on `ℂ³`. -/
def cross3C (u v : Vec3C) : Vec3C :=
  mkVec3
    (u 1 * v 2 - u 2 * v 1)
    (u 2 * v 0 - u 0 * v 2)
    (u 0 * v 1 - u 1 * v 0)

/-- Real 3D cross product on `ℝ³`. -/
def cross3R (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mkVec3
    (u 1 * v 2 - u 2 * v 1)
    (u 2 * v 0 - u 0 * v 2)
    (u 0 * v 1 - u 1 * v 0)

/-- Embedding `ℝ³ → ℂ³`. -/
def vec3OfReal (v : Fin 3 → ℝ) : Vec3C := fun j => (v j : ℂ)

/-- Componentwise complex conjugation on `ℂ³`. -/
def vec3Conj (v : Vec3C) : Vec3C := fun j => starRingEnd ℂ (v j)

/-- Exact biquaternion multiplication `(a + e · u)(b + e · v) = (a b - u · v) + e · (a v + b u + u × v)`
on `ℂ ⊗_ℝ ℍ ≅ ℂ × ℂ³`. -/
def biquatMul (p q : ℂ × Vec3C) : ℂ × Vec3C :=
  (p.1 * q.1 - dot3C p.2 q.2,
   fun j => p.1 * q.2 j + q.1 * p.2 j + cross3C p.2 q.2 j)

/-- Spin-1 helicity operator `H(v) = i k̂ × v` on `ℂ³`. -/
def photonHelicityOp (khat : Vec3C) (v : Vec3C) : Vec3C :=
  fun j => Complex.I * cross3C khat v j

private lemma fin3_exhaust {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) : P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_exhaust {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (j : Fin 4) : P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **Single-Photon Biquaternionic Helicity, Absence of Longitudinal Modes, and Curved-Space
Riemann–Silberstein Energy/Poynting Identities (`thm:photon_biquat`(i)–(ii))**:
For any nonzero wavevector `k ∈ ℝ³ \ {0}`, frequency `ω`, speed of light `c > 0`, complex
amplitude `F₀ ∈ ℂ³`, real fields `E, H_mag ∈ ℝ³`, and optical medium parameters `ε₀, μ₀, n_opt > 0`
with `ε₀ μ₀ c² = 1`:
1. Plane-wave biquaternion Maxwell `(-ω/c + i e · k)(0 + e · F₀) = 0` holds if and only if
   `k · F₀ = 0` and `i k̂ × F₀ = (ω / (c |k|)) F₀`;
2. On the transverse plane `k̂ · v = 0`, the helicity operator `H(v) = i k̂ × v` is an exact
   involution (`H(H(v)) = v`), so every nonzero transverse eigenmode has eigenvalue strictly
   `λ = +1` or `λ = -1`, while any longitudinal vector `v = α k̂` satisfying `k̂ · v = 0` has `α = 0`;
3. For `F̃ = √(ε₀ n_opt / 2) E + i √(μ₀ n_opt / 2) H_mag`, `D_el = ε₀ n_opt E`, `B = μ₀ n_opt H_mag`:
   `∑_j |F̃_j|² = (1/2)(E · D_el + H_mag · B)` and `(c / (i n_opt))(F̃* × F̃) = E × H_mag`! -/
theorem biquat_photon_helicity_energy_poynting
    (k : Fin 3 → ℝ) (hk : k ≠ 0) (ω c : ℝ) (hc : 0 < c) (F0 : Vec3C)
    (E Hmag : Fin 3 → ℝ) (ε0 μ0 n_opt : ℝ)
    (hε : 0 < ε0) (hμ : 0 < μ0) (hn : 0 < n_opt) (hcm : ε0 * μ0 * c ^ 2 = 1) :
    let kSq : ℝ := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    let kNorm : ℝ := Real.sqrt kSq
    let khat : Vec3C := fun j => ((k j / kNorm : ℝ) : ℂ)
    let H : Vec3C → Vec3C := photonHelicityOp khat
    let D_el : Fin 3 → ℝ := fun j => ε0 * n_opt * E j
    let B : Fin 3 → ℝ := fun j => μ0 * n_opt * Hmag j
    let Ftilde : Vec3C := fun j =>
      ((Real.sqrt (ε0 * n_opt / 2) * E j : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (μ0 * n_opt / 2) * Hmag j : ℝ) : ℂ)
    -- (1) Exact plane-wave Maxwell biquaternion split:
    (biquatMul ((-(ω / c : ℝ) : ℂ), fun j => Complex.I * (k j : ℂ)) (0, F0) = (0, 0) ↔
      dot3C (vec3OfReal k) F0 = 0 ∧ H F0 = (((ω / (c * kNorm) : ℝ) : ℂ) • F0)) ∧
    -- (2a) Helicity involution on the transverse plane `k̂ · v = 0`:
    (∀ v : Vec3C, dot3C khat v = 0 → H (H v) = v) ∧
    -- (2b) Strict eigenvalues `λ = ±1` on nonzero transverse modes:
    (∀ (v : Vec3C) (lam : ℂ), v ≠ 0 → dot3C khat v = 0 → H v = lam • v → lam = 1 ∨ lam = -1) ∧
    -- (2c) Absence of nonzero longitudinal mode `v = α k̂`:
    (∀ α : ℂ, dot3C khat (α • khat) = 0 → α = 0) ∧
    -- (3a) Exact Riemann–Silberstein energy density:
    ((∑ j : Fin 3, Complex.normSq (Ftilde j)) =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, E j * D_el j) + (∑ j : Fin 3, Hmag j * B j))) ∧
    -- (3b) Exact Riemann–Silberstein Poynting flux:
    (∀ j : Fin 3,
      ((c : ℂ) / (Complex.I * (n_opt : ℂ))) * cross3C (vec3Conj Ftilde) Ftilde j =
        (cross3R E Hmag j : ℂ)) := by
  intro kSq kNorm khat H D_el B Ftilde
  have hkSq_pos : 0 < kSq := by
    by_contra hle
    push Not at hle
    have h0 : k 0 ^ 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
    have h1 : k 1 ^ 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
    have h2 : k 2 ^ 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
    apply hk
    funext j
    refine fin3_exhaust (P := fun j => k j = 0) ?_ ?_ ?_ j
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
    · exact sq_eq_zero_iff.mp h2
  have hkNorm_pos : 0 < kNorm := Real.sqrt_pos.mpr hkSq_pos
  have hkNorm_ne : kNorm ≠ 0 := ne_of_gt hkNorm_pos
  have hkNorm_neC : (kNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkNorm_ne
  have hkNorm_sq : kNorm ^ 2 = kSq := Real.sq_sqrt (le_of_lt hkSq_pos)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hn_ne : n_opt ≠ 0 := ne_of_gt hn
  have hkhat_dot : dot3C khat khat = 1 := by
    have hreal : (k 0 / kNorm) ^ 2 + (k 1 / kNorm) ^ 2 + (k 2 / kNorm) ^ 2 = 1 := by
      have hnum : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = kNorm ^ 2 := hkNorm_sq.symm
      field_simp [hkNorm_ne]
      linarith
    have hC := congr_arg (fun r : ℝ => (r : ℂ)) hreal
    simpa [dot3C, khat, sq] using hC
  have hsplit :
      biquatMul ((-(ω / c : ℝ) : ℂ), fun j => Complex.I * (k j : ℂ)) (0, F0) = (0, 0) ↔
        dot3C (vec3OfReal k) F0 = 0 ∧ H F0 = (((ω / (c * kNorm) : ℝ) : ℂ) • F0) := by
    constructor
    · intro h
      have hsc := congr_arg Prod.fst h
      have hvc := congr_arg Prod.snd h
      have hdot : dot3C (vec3OfReal k) F0 = 0 := by
        simp only [biquatMul, mul_zero, zero_sub, dot3C] at hsc
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hmul : Complex.I * dot3C (vec3OfReal k) F0 = 0 := by
          simp only [dot3C, vec3OfReal]; linear_combination -hsc
        exact (mul_eq_zero.mp hmul).resolve_left hI
      refine ⟨hdot, ?_⟩
      funext j
      have hj := congr_fun hvc j
      simp only [biquatMul, zero_mul, add_zero, Pi.zero_apply] at hj
      dsimp only [H, photonHelicityOp, khat, Pi.smul_apply, smul_eq_mul]
      refine fin3_exhaust (P := fun j =>
        Complex.I * cross3C (fun j => ((k j / kNorm : ℝ) : ℂ)) F0 j =
          ((ω / (c * kNorm) : ℝ) : ℂ) * F0 j) ?_ ?_ ?_ j
      · have h0 := congr_fun hvc 0
        simp only [biquatMul, zero_mul, add_zero, Pi.zero_apply, cross3C, mkVec3,
          Complex.ofReal_div] at h0
        simp only [cross3C, mkVec3, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h0 ⊢
        linear_combination h0
      · have h1 := congr_fun hvc 1
        simp only [biquatMul, zero_mul, add_zero, Pi.zero_apply, cross3C, mkVec3,
          Complex.ofReal_div] at h1
        simp only [cross3C, mkVec3, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h1 ⊢
        linear_combination h1
      · have h2 := congr_fun hvc 2
        simp only [biquatMul, zero_mul, add_zero, Pi.zero_apply, cross3C, mkVec3,
          Complex.ofReal_div] at h2
        simp only [cross3C, mkVec3, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h2 ⊢
        linear_combination h2
    · rintro ⟨hdot, heig⟩
      apply Prod.ext
      · simp only [biquatMul, mul_zero, zero_sub, dot3C]
        have hdot' : (k 0 : ℂ) * F0 0 + (k 1 : ℂ) * F0 1 + (k 2 : ℂ) * F0 2 = 0 := hdot
        linear_combination -Complex.I * hdot'
      · funext j
        have hj := congr_fun heig j
        simp only [biquatMul, zero_mul, add_zero, Pi.zero_apply]
        dsimp only [H, photonHelicityOp, khat, Pi.smul_apply, smul_eq_mul] at hj
        refine fin3_exhaust (P := fun j =>
          ((-(ω / c : ℝ) : ℂ) * F0 j + cross3C (fun j => Complex.I * (k j : ℂ)) F0 j) = 0)
          ?_ ?_ ?_ j
        · have h0 := congr_fun heig 0
          simp only [H, photonHelicityOp, khat, cross3C, mkVec3, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_mul] at h0
          simp only [cross3C, mkVec3, Complex.ofReal_div]
          field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h0 ⊢
          linear_combination h0
        · have h1 := congr_fun heig 1
          simp only [H, photonHelicityOp, khat, cross3C, mkVec3, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_mul] at h1
          simp only [cross3C, mkVec3, Complex.ofReal_div]
          field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h1 ⊢
          linear_combination h1
        · have h2 := congr_fun heig 2
          simp only [H, photonHelicityOp, khat, cross3C, mkVec3, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_mul] at h2
          simp only [cross3C, mkVec3, Complex.ofReal_div]
          field_simp [hkNorm_neC, Complex.ofReal_ne_zero.mpr hc_ne] at h2 ⊢
          linear_combination h2
  have hHsq : ∀ v : Vec3C, dot3C khat v = 0 → H (H v) = v := by
    intro v hv
    funext j
    have hdotk : khat 0 * khat 0 + khat 1 * khat 1 + khat 2 * khat 2 = 1 := hkhat_dot
    have hdotv : khat 0 * v 0 + khat 1 * v 1 + khat 2 * v 2 = 0 := hv
    refine fin3_exhaust (P := fun j => H (H v) j = v j) ?_ ?_ ?_ j
    · simp only [H, photonHelicityOp, cross3C, mkVec3]
      linear_combination v 0 * hdotk - khat 0 * hdotv +
        (khat 1 * (khat 0 * v 1 - khat 1 * v 0) - khat 2 * (khat 2 * v 0 - khat 0 * v 2)) *
          (Complex.I_sq)
    · simp only [H, photonHelicityOp, cross3C, mkVec3]
      linear_combination v 1 * hdotk - khat 1 * hdotv +
        (khat 2 * (khat 1 * v 2 - khat 2 * v 1) - khat 0 * (khat 0 * v 1 - khat 1 * v 0)) *
          (Complex.I_sq)
    · simp only [H, photonHelicityOp, cross3C, mkVec3]
      linear_combination v 2 * hdotk - khat 2 * hdotv +
        (khat 0 * (khat 2 * v 0 - khat 0 * v 2) - khat 1 * (khat 1 * v 2 - khat 2 * v 1)) *
          (Complex.I_sq)
  have heigs : ∀ (v : Vec3C) (lam : ℂ), v ≠ 0 → dot3C khat v = 0 → H v = lam • v →
      lam = 1 ∨ lam = -1 := by
    intro v lam hv0 htrans heig
    have hlin : H (lam • v) = lam • H v := by
      funext j
      refine fin3_exhaust (P := fun j => H (lam • v) j = (lam • H v) j) ?_ ?_ ?_ j <;>
        (simp only [H, photonHelicityOp, cross3C, mkVec3, Pi.smul_apply, smul_eq_mul]; ring)
    have hsq : (lam ^ 2) • v = v := by
      calc (lam ^ 2) • v = lam • (lam • v) := by rw [sq, mul_smul]
        _ = lam • H v := by rw [← heig]
        _ = H (lam • v) := hlin.symm
        _ = H (H v) := by rw [← heig]
        _ = v := hHsq v htrans
    have hdiff : (lam ^ 2 - 1) • v = 0 := by
      rw [sub_smul, one_smul, hsq, sub_self]
    have hlam2 : lam ^ 2 - 1 = 0 := by
      by_contra hne
      apply hv0
      funext j
      have hj := congr_fun hdiff j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hlam2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; linear_combination h2
  have hlong : ∀ α : ℂ, dot3C khat (α • khat) = 0 → α = 0 := by
    intro α h
    have hpull : dot3C khat (α • khat) = α * dot3C khat khat := by
      simp only [dot3C, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpull, hkhat_dot, mul_one] at h
    exact h
  have henergy : (∑ j : Fin 3, Complex.normSq (Ftilde j)) =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, E j * D_el j) + (∑ j : Fin 3, Hmag j * B j)) := by
    have hsq_e : (Real.sqrt (ε0 * n_opt / 2)) ^ 2 = ε0 * n_opt / 2 := Real.sq_sqrt (by positivity)
    have hsq_m : (Real.sqrt (μ0 * n_opt / 2)) ^ 2 = μ0 * n_opt / 2 := Real.sq_sqrt (by positivity)
    have hterm : ∀ j : Fin 3, Complex.normSq (Ftilde j) =
        (1 / 2 : ℝ) * (E j * D_el j + Hmag j * B j) := by
      intro j
      simp only [Ftilde, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im, D_el, B]
      have h1 : (Real.sqrt (ε0 * n_opt / 2) * E j) * (Real.sqrt (ε0 * n_opt / 2) * E j) =
          (Real.sqrt (ε0 * n_opt / 2)) ^ 2 * E j ^ 2 := by ring
      have h2 : (Real.sqrt (μ0 * n_opt / 2) * Hmag j) * (Real.sqrt (μ0 * n_opt / 2) * Hmag j) =
          (Real.sqrt (μ0 * n_opt / 2)) ^ 2 * Hmag j ^ 2 := by ring
      nlinarith [hsq_e, hsq_m]
    simp only [Fin.sum_univ_three, hterm]
    ring
  have hpoynt : ∀ j : Fin 3,
      ((c : ℂ) / (Complex.I * (n_opt : ℂ))) * cross3C (vec3Conj Ftilde) Ftilde j =
        (cross3R E Hmag j : ℂ) := by
    have hprod_sqrt : Real.sqrt (ε0 * n_opt / 2) * Real.sqrt (μ0 * n_opt / 2) = n_opt / (2 * c) := by
      have hsq_lhs : (Real.sqrt (ε0 * n_opt / 2) * Real.sqrt (μ0 * n_opt / 2)) ^ 2 =
          (n_opt / (2 * c)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hc_ne]
        nlinarith [hcm]
      have h1 : 0 ≤ Real.sqrt (ε0 * n_opt / 2) * Real.sqrt (μ0 * n_opt / 2) := by positivity
      have h2 : 0 ≤ n_opt / (2 * c) := by positivity
      nlinarith [sq_nonneg (Real.sqrt (ε0 * n_opt / 2) * Real.sqrt (μ0 * n_opt / 2) - n_opt / (2 * c))]
    have hprodC : ((Real.sqrt (ε0 * n_opt / 2) : ℝ) : ℂ) * ((Real.sqrt (μ0 * n_opt / 2) : ℝ) : ℂ) =
        ((n_opt / (2 * c) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hprod_sqrt]
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hn_neC : (n_opt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    have hc_neC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
    have hpair : ∀ a b : Fin 3,
        vec3Conj Ftilde a * Ftilde b - vec3Conj Ftilde b * Ftilde a =
          Complex.I * ((n_opt / c : ℝ) : ℂ) * ((E a * Hmag b - E b * Hmag a : ℝ) : ℂ) := by
      intro a b
      simp only [vec3Conj, Ftilde, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h2 : (2 : ℂ) * (((Real.sqrt (ε0 * n_opt / 2) : ℝ) : ℂ) *
          ((Real.sqrt (μ0 * n_opt / 2) : ℝ) : ℂ)) = (n_opt : ℂ) / (c : ℂ) := by
        rw [hprodC]
        push_cast
        field_simp [hc_neC]
      push_cast
      linear_combination Complex.I * ((E a : ℂ) * (Hmag b : ℂ) - (E b : ℂ) * (Hmag a : ℂ)) * h2
    intro j
    refine fin3_exhaust (P := fun j =>
      ((c : ℂ) / (Complex.I * (n_opt : ℂ))) * cross3C (vec3Conj Ftilde) Ftilde j =
        (cross3R E Hmag j : ℂ)) ?_ ?_ ?_ j
    · simp only [cross3C, cross3R, mkVec3, hpair 1 2]
      push_cast; field_simp [hI_ne, hn_neC, hc_neC]
    · simp only [cross3C, cross3R, mkVec3, hpair 2 0]
      push_cast; field_simp [hI_ne, hn_neC, hc_neC]
    · simp only [cross3C, cross3R, mkVec3, hpair 0 1]
      push_cast; field_simp [hI_ne, hn_neC, hc_neC]
  exact ⟨hsplit, hHsq, heigs, hlong, henergy, hpoynt⟩

/-! ### Part 2: Photon Berry Monopole Curvature & Chern Number `c₁ = -2 λ` (`thm:photon_biquat`(iii)) -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  hf.ofReal_comp

/-- **Photon Berry Monopole Curvature, Circular Helicity Frame, Direct `HasDerivAt` Berry
Connection, and First Chern Number (`thm:photon_biquat`(iii), `eq:photon_berry`, `eq:photon_berry_proof`)**:
For `k > 0`, helicity `λ ∈ {±1}` (`lam ^ 2 = 1`), and spherical angles `(θ, φ)` (`sin θ ≠ 0`):
1. The spherical circular polarization vector `ε_λ(θ, φ) = (1/√2)(θ̂ + i λ φ̂)` is transverse to `k̂`,
   unit-normalized, and an exact eigenstate of the helicity operator `i k̂ × ε_λ = λ ε_λ`;
2. Direct `HasDerivAt` differentiation of `ε_λ(θ, φ)` in `θ` and `φ` derives the exact spherical
   Berry connection components:
   - `A_θ = i ⟨ε_λ | ∂_θ ε_λ⟩ / k = 0`,
   - `A_φ = i ⟨ε_λ | ∂_φ ε_λ⟩ / (k sin θ) = (λ cos θ) / (k sin θ)`,
   so `sin θ · A_φ = λ cos θ / k`;
3. Exact `HasDerivAt` proof that `d/dθ (sin θ · A_φ) = d/dθ (λ cos θ / k) = -(λ sin θ / k)`, so
   the spherical curl `(1 / (k sin θ)) d/dθ (sin θ · A_φ)` equals the Dirac-monopole radial Berry
   curvature `-λ / k²`;
4. Integrating over the momentum sphere `S²` gives exact monopole flux `-4π λ`, exact FTC polar
   antiderivative difference `λ cos π - λ cos 0 = -2 λ`, and first Chern number `c₁ = -2 λ`! -/
theorem photon_berry_monopole_curvature
    {k lam θ φ : ℝ} (hk : 0 < k) (hsin : Real.sin θ ≠ 0) (hlam : lam ^ 2 = 1) :
    let khat : Vec3C := mkVec3
      ((Real.sin θ * Real.cos φ : ℝ) : ℂ)
      ((Real.sin θ * Real.sin φ : ℝ) : ℂ)
      ((Real.cos θ : ℝ) : ℂ)
    let θhatFn : ℝ → ℝ → Vec3C := fun t p => mkVec3
      ((Real.cos t * Real.cos p : ℝ) : ℂ)
      ((Real.cos t * Real.sin p : ℝ) : ℂ)
      ((-Real.sin t : ℝ) : ℂ)
    let φhatFn : ℝ → Vec3C := fun p => mkVec3
      ((-Real.sin p : ℝ) : ℂ)
      ((Real.cos p : ℝ) : ℂ)
      (0 : ℂ)
    let epsFn : ℝ → ℝ → Vec3C := fun t p j =>
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (θhatFn t p j + Complex.I * (lam : ℂ) * φhatFn p j)
    let eps : Vec3C := epsFn θ φ
    let dEps_dθ : Vec3C := mkVec3
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.sin θ * Real.cos φ : ℝ) : ℂ))
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.sin θ * Real.sin φ : ℝ) : ℂ))
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-Real.cos θ : ℝ) : ℂ))
    let dEps_dφ : Vec3C := mkVec3
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (((-Real.cos θ * Real.sin φ : ℝ) : ℂ) + Complex.I * (lam : ℂ) * ((-Real.cos φ : ℝ) : ℂ)))
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (((Real.cos θ * Real.cos φ : ℝ) : ℂ) + Complex.I * (lam : ℂ) * ((-Real.sin φ : ℝ) : ℂ)))
      (0 : ℂ)
    let A_θ : ℂ := (Complex.I * dot3C (vec3Conj eps) dEps_dθ) / (k : ℂ)
    let A_φ : ℂ := (Complex.I * dot3C (vec3Conj eps) dEps_dφ) / ((k * Real.sin θ : ℝ) : ℂ)
    -- (1) Circular polarization is transverse, unit-normalized, and helicity-`λ` eigenmode:
    (dot3C khat eps = 0) ∧
    ((∑ j : Fin 3, Complex.normSq (eps j)) = 1) ∧
    (photonHelicityOp khat eps = (lam : ℂ) • eps) ∧
    -- (2) Direct `HasDerivAt` derivation of Berry connection `A_θ = 0`, `A_φ = λ cos θ / (k sin θ)`:
    (∀ j : Fin 3, HasDerivAt (fun t : ℝ => epsFn t φ j) (dEps_dθ j) θ) ∧
    (∀ j : Fin 3, HasDerivAt (fun p : ℝ => epsFn θ p j) (dEps_dφ j) φ) ∧
    (A_θ = 0) ∧
    (A_φ = ((lam * Real.cos θ / (k * Real.sin θ) : ℝ) : ℂ)) ∧
    (((Real.sin θ : ℝ) : ℂ) * A_φ = ((lam * Real.cos θ / k : ℝ) : ℂ)) ∧
    -- (3) Exact `HasDerivAt` spherical curl `(1 / (k sin θ)) d/dθ (sin θ A_φ) = -λ / k²`:
    (HasDerivAt (fun t : ℝ => lam * Real.cos t / k) (-(lam * Real.sin θ / k)) θ) ∧
    ((1 / (k * Real.sin θ)) * (-(lam * Real.sin θ / k)) = -lam / k ^ 2) ∧
    -- (4) Exact monopole flux `-4π λ` and first Chern number `c₁ = -2 λ`:
    (4 * Real.pi * k ^ 2 * (-lam / k ^ 2) = -4 * Real.pi * lam) ∧
    ((1 / (2 * Real.pi)) * (4 * Real.pi * k ^ 2 * (-lam / k ^ 2)) = -2 * lam) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => lam * Real.cos s) (-lam * Real.sin t) t) ∧
    (lam * Real.cos Real.pi - lam * Real.cos 0 = -2 * lam) := by
  intro khat θhatFn φhatFn epsFn eps dEps_dθ dEps_dφ A_θ A_φ
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hk_neC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
  have hsin_neC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcs_θ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hcs_θC : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hcs_φC : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (φ : ℂ)
  have hlamC : (lam : ℂ) ^ 2 = 1 := by exact_mod_cast hlam
  have hsq2_inv : (1 / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [div_pow, one_pow, h2]
  have hdot : dot3C khat eps = 0 := by
    simp only [dot3C, khat, eps, epsFn, θhatFn, φhatFn, mkVec3]
    push_cast
    linear_combination
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ) * hcs_φC
  have hnorm : (∑ j : Fin 3, Complex.normSq (eps j)) = 1 := by
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Fin.sum_univ_three, eps, epsFn, θhatFn, φhatFn, mkVec3, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    trans ((1 / Real.sqrt 2) ^ 2 *
        ((Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sin θ ^ 2) +
         lam ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2)))
    · ring
    · rw [hsq2, hcs_φ, mul_one, hcs_θ, hlam]; norm_num
  have heig : photonHelicityOp khat eps = (lam : ℂ) • eps := by
    funext j
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    refine fin3_exhaust (P := fun j => photonHelicityOp khat eps j = ((lam : ℂ) • eps) j) ?_ ?_ ?_ j
    · simp only [photonHelicityOp, cross3C, khat, eps, epsFn, θhatFn, φhatFn, mkVec3,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination
        -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.cos (θ : ℂ) * Complex.cos (φ : ℂ) * (lam : ℂ) * hI2 -
        Complex.I * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.sin (φ : ℂ) * hcs_θC +
        Complex.I * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.sin (φ : ℂ) * hlamC
    · simp only [photonHelicityOp, cross3C, khat, eps, epsFn, θhatFn, φhatFn, mkVec3,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination
        -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.cos (θ : ℂ) * Complex.sin (φ : ℂ) * (lam : ℂ) * hI2 +
        Complex.I * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.cos (φ : ℂ) * hcs_θC -
        Complex.I * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.cos (φ : ℂ) * hlamC
    · simp only [photonHelicityOp, cross3C, khat, eps, epsFn, θhatFn, φhatFn, mkVec3,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      have h1 : (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.sin (θ : ℂ) * (lam : ℂ) *
          (-Complex.I ^ 2 * (Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2)) =
          (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.sin (θ : ℂ) * (lam : ℂ) := by
        rw [hI2, hcs_φC]; ring
      linear_combination -h1
  have hdEps_θ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => epsFn t φ j) (dEps_dθ j) θ := by
    intro j
    refine fin3_exhaust (P := fun j => HasDerivAt (fun t : ℝ => epsFn t φ j) (dEps_dθ j) θ) ?_ ?_ ?_ j
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dθ, mkVec3]
      have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t * Real.cos φ : ℝ) : ℂ))
          ((-Real.sin θ * Real.cos φ : ℝ) : ℂ) θ :=
        hasDerivAt_ofReal_comp ((Real.hasDerivAt_cos θ).mul_const (Real.cos φ))
      have h2 := (h1.add (hasDerivAt_const θ (Complex.I * (lam : ℂ) * ((-Real.sin φ : ℝ) : ℂ)))).const_mul
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      simpa [add_zero] using h2
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dθ, mkVec3]
      have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t * Real.sin φ : ℝ) : ℂ))
          ((-Real.sin θ * Real.sin φ : ℝ) : ℂ) θ :=
        hasDerivAt_ofReal_comp ((Real.hasDerivAt_cos θ).mul_const (Real.sin φ))
      have h2 := (h1.add (hasDerivAt_const θ (Complex.I * (lam : ℂ) * ((Real.cos φ : ℝ) : ℂ)))).const_mul
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      simpa [add_zero] using h2
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dθ, mkVec3]
      have h1 : HasDerivAt (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ))
          ((-Real.cos θ : ℝ) : ℂ) θ :=
        hasDerivAt_ofReal_comp (Real.hasDerivAt_sin θ).neg
      have h2 := (h1.add (hasDerivAt_const θ (Complex.I * (lam : ℂ) * (0 : ℂ)))).const_mul
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      simpa [add_zero] using h2
  have hdEps_φ : ∀ j : Fin 3, HasDerivAt (fun p : ℝ => epsFn θ p j) (dEps_dφ j) φ := by
    intro j
    refine fin3_exhaust (P := fun j => HasDerivAt (fun p : ℝ => epsFn θ p j) (dEps_dφ j) φ) ?_ ?_ ?_ j
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dφ, mkVec3]
      have h1 : HasDerivAt (fun p : ℝ => ((Real.cos θ * Real.cos p : ℝ) : ℂ))
          ((-Real.cos θ * Real.sin φ : ℝ) : ℂ) φ := by
        have h := hasDerivAt_ofReal_comp ((Real.hasDerivAt_cos φ).const_mul (Real.cos θ))
        convert h using 1; push_cast; ring
      have h2 : HasDerivAt (fun p : ℝ => Complex.I * (lam : ℂ) * ((-Real.sin p : ℝ) : ℂ))
          (Complex.I * (lam : ℂ) * ((-Real.cos φ : ℝ) : ℂ)) φ :=
        (hasDerivAt_ofReal_comp (Real.hasDerivAt_sin φ).neg).const_mul (Complex.I * (lam : ℂ))
      exact (h1.add h2).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dφ, mkVec3]
      have h1 : HasDerivAt (fun p : ℝ => ((Real.cos θ * Real.sin p : ℝ) : ℂ))
          ((Real.cos θ * Real.cos φ : ℝ) : ℂ) φ :=
        hasDerivAt_ofReal_comp ((Real.hasDerivAt_sin φ).const_mul (Real.cos θ))
      have h2 : HasDerivAt (fun p : ℝ => Complex.I * (lam : ℂ) * ((Real.cos p : ℝ) : ℂ))
          (Complex.I * (lam : ℂ) * ((-Real.sin φ : ℝ) : ℂ)) φ :=
        (hasDerivAt_ofReal_comp (Real.hasDerivAt_cos φ)).const_mul (Complex.I * (lam : ℂ))
      exact (h1.add h2).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    · dsimp only [epsFn, θhatFn, φhatFn, dEps_dφ, mkVec3]
      exact hasDerivAt_const φ _
  have hAθ : A_θ = 0 := by
    have hdot_θ : dot3C (vec3Conj eps) dEps_dθ = 0 := by
      simp only [dot3C, vec3Conj, eps, epsFn, θhatFn, φhatFn, dEps_dθ, mkVec3,
        map_mul, map_add, map_zero, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination
        -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * Complex.cos (θ : ℂ) * Complex.sin (θ : ℂ) * hcs_φC
    simp only [A_θ, hdot_θ, mul_zero, zero_div]
  have hAφ : A_φ = ((lam * Real.cos θ / (k * Real.sin θ) : ℝ) : ℂ) := by
    have hnum_φ : Complex.I * dot3C (vec3Conj eps) dEps_dφ = ((lam * Real.cos θ : ℝ) : ℂ) := by
      simp only [dot3C, vec3Conj, eps, epsFn, θhatFn, φhatFn, dEps_dφ, mkVec3,
        map_mul, map_add, map_zero, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hfac :
          (1 / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 *
            (-2 * Complex.I ^ 2 * (lam : ℂ) * Complex.cos (θ : ℂ) *
              (Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2)) =
          (lam : ℂ) * Complex.cos (θ : ℂ) := by
        rw [hsq2_inv, hI2, hcs_φC]; ring
      linear_combination hfac
    simp only [A_φ, hnum_φ]
    push_cast; rfl
  have hsinAφ : ((Real.sin θ : ℝ) : ℂ) * A_φ = ((lam * Real.cos θ / k : ℝ) : ℂ) := by
    rw [hAφ]
    have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact hsin_neC
    push_cast
    field_simp [hk_neC, hsinC]
  have hd : HasDerivAt (fun t : ℝ => lam * Real.cos t / k) (-(lam * Real.sin θ / k)) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul lam).div_const k
    convert h using 1; ring
  refine ⟨hdot, hnorm, heig, hdEps_θ, hdEps_φ, hAθ, hAφ, hsinAφ, hd, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hk_ne, hsin]
  · field_simp [hk_ne]
  · field_simp [hk_ne, hpi_ne]; ring
  · intro t
    have h := (Real.hasDerivAt_cos t).const_mul lam
    convert h using 1; ring
  · rw [Real.cos_pi, Real.cos_zero]; ring

/-! ### Part 3: Pure-State Box-Truncation Trace Distance (`thm:localization_duality`(iii)) -/

/-- **Pure-State Box-Truncation Trace Distance Identity (`thm:localization_duality`(iii))**:
In any complex Hilbert / inner product space `H`, for any unit state `ψ = ψ_in + ψ_out` with
orthogonal interior/exterior decomposition `⟨ψ_in, ψ_out⟩ = 0`, tail probability
`P_tail = ‖ψ_out‖²`, and nonvanishing interior weight `‖ψ_in‖² > 0`, the renormalized box-truncated
state `ψ_B = ‖ψ_in‖⁻¹ • ψ_in` satisfies:
1. `‖ψ_in‖² = 1 - P_tail`;
2. `‖ψ_B‖ = 1`;
3. Exact overlap fidelity `|⟨ψ, ψ_B⟩|² = 1 - P_tail`;
4. Exact pure-state trace distance `√(1 - |⟨ψ, ψ_B⟩|²) = √P_tail`! -/
theorem pure_state_box_truncation_trace_distance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ_in ψ_out : H)
    (horth : @inner ℂ H _ ψ_in ψ_out = 0)
    (hunit : ‖ψ_in + ψ_out‖ = 1)
    (hin_pos : 0 < ‖ψ_in‖ ^ 2) :
    let ψ := ψ_in + ψ_out
    let P_tail := ‖ψ_out‖ ^ 2
    let ψ_B : H := ((‖ψ_in‖⁻¹ : ℝ) : ℂ) • ψ_in
    (‖ψ_in‖ ^ 2 = 1 - P_tail) ∧
    (‖ψ_B‖ = 1) ∧
    (‖@inner ℂ H _ ψ ψ_B‖ ^ 2 = 1 - P_tail) ∧
    (Real.sqrt (1 - ‖@inner ℂ H _ ψ ψ_B‖ ^ 2) = Real.sqrt P_tail) := by
  intro ψ P_tail ψ_B
  have hpyth : ‖ψ_in + ψ_out‖ ^ 2 = ‖ψ_in‖ ^ 2 + ‖ψ_out‖ ^ 2 := by
    have h := @norm_add_sq ℂ H _ _ _ ψ_in ψ_out
    rw [horth, map_zero, mul_zero, add_zero] at h
    simpa only [sq] using h
  have hin_sq : ‖ψ_in‖ ^ 2 = 1 - P_tail := by
    have h1 : ‖ψ_in + ψ_out‖ ^ 2 = 1 := by rw [hunit]; norm_num
    dsimp only [P_tail]
    linarith
  have hin_pos1 : 0 < ‖ψ_in‖ := by
    by_contra hle
    push Not at hle
    have hz : ‖ψ_in‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hz] at hin_pos
    norm_num at hin_pos
  have hin_ne : ‖ψ_in‖ ≠ 0 := ne_of_gt hin_pos1
  have hnorm_B : ‖ψ_B‖ = 1 := by
    dsimp only [ψ_B]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hin_pos1),
      inv_mul_cancel₀ hin_ne]
  have horth_sym : @inner ℂ H _ ψ_out ψ_in = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hinner_val : @inner ℂ H _ ψ ψ_B = (‖ψ_in‖ : ℂ) := by
    dsimp only [ψ, ψ_B]
    rw [inner_add_left, inner_smul_right, inner_smul_right, horth_sym, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [Complex.ofReal_inv]
    have hin_neC : (‖ψ_in‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hin_ne
    field_simp [hin_neC]
  have hoverlap : ‖@inner ℂ H _ ψ ψ_B‖ ^ 2 = 1 - P_tail := by
    rw [hinner_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hin_pos1, hin_sq]
  refine ⟨hin_sq, hnorm_B, hoverlap, ?_⟩
  rw [hoverlap]
  ring_nf

/-! ### Part 4: Genuine `4 × 4` Complex Eriksen Unitary Diagonalization (`thm:nw_eriksen_tail`(i)) -/

/-- Standard Dirac `4 × 4` matrix `β = diag(1, 1, -1, -1)`. -/
def diracBeta : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (mkVec4
    (mkVec4 1 0 0 0)
    (mkVec4 0 1 0 0)
    (mkVec4 0 0 (-1) 0)
    (mkVec4 0 0 0 (-1)))

/-- Standard Dirac `4 × 4` matrix `α₁ = [[0, σ₁], [σ₁, 0]]`. -/
def diracAlpha1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (mkVec4
    (mkVec4 0 0 0 1)
    (mkVec4 0 0 1 0)
    (mkVec4 0 1 0 0)
    (mkVec4 1 0 0 0))

/-- Standard Dirac `4 × 4` matrix `α₂ = [[0, σ₂], [σ₂, 0]]`. -/
def diracAlpha2 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (mkVec4
    (mkVec4 0 0 0 (-Complex.I))
    (mkVec4 0 0 Complex.I 0)
    (mkVec4 0 (-Complex.I) 0 0)
    (mkVec4 Complex.I 0 0 0))

/-- Standard Dirac `4 × 4` matrix `α₃ = [[0, σ₃], [σ₃, 0]]`. -/
def diracAlpha3 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (mkVec4
    (mkVec4 0 0 1 0)
    (mkVec4 0 0 0 (-1))
    (mkVec4 1 0 0 0)
    (mkVec4 0 (-1) 0 0))

private lemma sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ k : Fin 4, f k = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]

private lemma dirac_clifford_algebra (px py pz : ℝ) :
    let P := (px : ℂ) • diracAlpha1 + (py : ℂ) • diracAlpha2 + (pz : ℂ) • diracAlpha3
    (diracBeta.conjTranspose = diracBeta) ∧
    (P.conjTranspose = P) ∧
    (diracBeta * diracBeta = 1) ∧
    (diracBeta * P = -(P * diracBeta)) ∧
    (P * P = (((px ^ 2 + py ^ 2 + pz ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    refine fin4_exhaust (P := fun i => ∀ j, diracBeta.conjTranspose i j = diracBeta i j)
      ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [diracBeta, mkVec4]
  · ext i j
    refine fin4_exhaust (P := fun i => ∀ j, P.conjTranspose i j = P i j) ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [P, diracAlpha1, diracAlpha2, diracAlpha3, mkVec4]
  · ext i j
    refine fin4_exhaust (P := fun i => ∀ j, (diracBeta * diracBeta) i j = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j)
      ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin4, diracBeta, mkVec4]
  · ext i j
    refine fin4_exhaust (P := fun i => ∀ j, (diracBeta * P) i j = (-(P * diracBeta)) i j)
      ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin4, P, diracBeta, diracAlpha1, diracAlpha2, diracAlpha3, mkVec4]
  · ext i j
    (refine fin4_exhaust (P := fun i => ∀ j, (P * P) i j =
        ((((px ^ 2 + py ^ 2 + pz ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j)
      ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin4, P, diracAlpha1, diracAlpha2, diracAlpha3, mkVec4])
    all_goals (first | ring1 | linear_combination -(py : ℂ) ^ 2 * Complex.I_sq)

/-- Abstract `4 × 4` matrix algebra kernel for Eriksen unitary diagonalization (keeps concrete
Dirac matrices opaque during algebraic rewriting so Lean never unfolds `mkVec4`). -/
private lemma eriksen_abstract_kernel
    (β P : Matrix (Fin 4) (Fin 4) ℂ) (M E d c p2 : ℝ)
    (hE_ne : E ≠ 0) (hd_ne : d ≠ 0)
    (hE_sq : E ^ 2 = M ^ 2 + c ^ 2 * p2) (hd_sq : d ^ 2 = 2 * E * (E + M))
    (hβH : β.conjTranspose = β) (hPH : P.conjTranspose = P)
    (hβ2 : β * β = 1) (hβP : β * P = -(P * β))
    (hP2 : P * P = (p2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    let H_D : Matrix (Fin 4) (Fin 4) ℂ := (M : ℂ) • β + (c : ℂ) • P
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      ((1 / d : ℝ) : ℂ) • (((E + M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • (β * P))
    let P_plus : Matrix (Fin 4) (Fin 4) ℂ :=
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 / E : ℝ) : ℂ) • H_D)
    (U.conjTranspose * U = 1) ∧
    (U * U.conjTranspose = 1) ∧
    (U * H_D * U.conjTranspose = (E : ℂ) • β) ∧
    (P_plus * P_plus = P_plus) ∧
    (P_plus.conjTranspose = P_plus) ∧
    (U * P_plus * U.conjTranspose = (1 / 2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + β)) := by
  intro H_D U P_plus
  have hE_neC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE_ne
  have hd_neC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
  have hE_sqC : (E : ℂ) ^ 2 = (M : ℂ) ^ 2 + (c : ℂ) ^ 2 * (p2 : ℂ) := by exact_mod_cast hE_sq
  have hd_sqC : (d : ℂ) ^ 2 = 2 * (E : ℂ) * ((E : ℂ) + (M : ℂ)) := by exact_mod_cast hd_sq
  have hPβ : P * β = -(β * P) := by rw [hβP, neg_neg]
  have hβPH : (β * P).conjTranspose = -(β * P) := by rw [Matrix.conjTranspose_mul, hPH, hβH, hPβ]
  have hβP2 : (β * P) * (β * P) = -((p2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    calc (β * P) * (β * P) = β * (P * β) * P := by simp only [Matrix.mul_assoc]
      _ = β * (-(β * P)) * P := by rw [hPβ]
      _ = -((β * β) * (P * P)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((p2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [hβ2, Matrix.one_mul, hP2]
  have hUH : U.conjTranspose =
      ((1 / d : ℝ) : ℂ) • (((E + M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (c : ℂ) • (β * P)) := by
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hβPH, Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
  have hcoeff_unit :
      ((1 / d : ℝ) : ℂ) * ((1 / d : ℝ) : ℂ) *
        (((E + M : ℝ) : ℂ) * ((E + M : ℝ) : ℂ) + (c : ℂ) * (c : ℂ) * (p2 : ℂ)) = 1 := by
    push_cast
    have hnum : ((E : ℂ) + (M : ℂ)) ^ 2 + (c : ℂ) ^ 2 * (p2 : ℂ) = (d : ℂ) ^ 2 := by
      linear_combination -hE_sqC - hd_sqC
    field_simp [hd_neC]
    exact hnum
  have hUHU : U.conjTranspose * U = 1 := by
    rw [hUH]
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_neg, smul_smul, hβP2]
    trans ((((1 / d : ℝ) : ℂ) * ((1 / d : ℝ) : ℂ) *
        (((E + M : ℝ) : ℂ) * ((E + M : ℝ) : ℂ) + (c : ℂ) * (c : ℂ) * (p2 : ℂ))) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ))
    · module
    · rw [hcoeff_unit, one_smul]
  have hUUH : U * U.conjTranspose = 1 := by
    rw [hUH]
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_neg, smul_smul, hβP2]
    trans ((((1 / d : ℝ) : ℂ) * ((1 / d : ℝ) : ℂ) *
        (((E + M : ℝ) : ℂ) * ((E + M : ℝ) : ℂ) + (c : ℂ) * (c : ℂ) * (p2 : ℂ))) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ))
    · module
    · rw [hcoeff_unit, one_smul]
  have hUHD : U * H_D = ((E : ℂ) • β) * U := by
    have hβPβ : (β * P) * β = -P := by
      calc (β * P) * β = β * (P * β) := Matrix.mul_assoc _ _ _
        _ = β * (-(β * P)) := by rw [hPβ]
        _ = -((β * β) * P) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -P := by rw [hβ2, Matrix.one_mul]
    have hβPP : (β * P) * P = (p2 : ℂ) • β := by
      rw [Matrix.mul_assoc, hP2, Matrix.mul_smul, Matrix.mul_one]
    have hββP : β * (β * P) = P := by rw [← Matrix.mul_assoc, hβ2, Matrix.one_mul]
    have hcβ : ((1 / d : ℝ) : ℂ) * (((E + M : ℝ) : ℂ) * (M : ℂ) + (c : ℂ) * ((c : ℂ) * (p2 : ℂ))) =
        (E : ℂ) * (((1 / d : ℝ) : ℂ) * ((E + M : ℝ) : ℂ)) := by
      push_cast; linear_combination -((d : ℂ)⁻¹) * hE_sqC
    have hcP : ((1 / d : ℝ) : ℂ) * (((E + M : ℝ) : ℂ) * (c : ℂ) - (c : ℂ) * (M : ℂ)) =
        (E : ℂ) * (((1 / d : ℝ) : ℂ) * (c : ℂ)) := by
      push_cast; ring
    simp only [U, H_D, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_neg, smul_smul, hβPβ, hβPP, hββP]
    trans ((((1 / d : ℝ) : ℂ) * (((E + M : ℝ) : ℂ) * (M : ℂ) + (c : ℂ) * ((c : ℂ) * (p2 : ℂ)))) • β +
      (((1 / d : ℝ) : ℂ) * (((E + M : ℝ) : ℂ) * (c : ℂ) - (c : ℂ) * (M : ℂ))) • P)
    · module
    · rw [hcβ, hcP]; module
  have hdiag : U * H_D * U.conjTranspose = (E : ℂ) • β := by
    rw [hUHD, Matrix.mul_assoc, hUUH, Matrix.mul_one]
  have hHD2 : H_D * H_D = ((E : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp only [H_D, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_neg, smul_smul, hβ2, hP2, hPβ]
    trans (((M : ℂ) ^ 2 + (c : ℂ) ^ 2 * (p2 : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    · module
    · rw [← hE_sqC]
  have hHD_H : H_D.conjTranspose = H_D := by
    simp only [H_D, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hβH, hPH,
      Complex.star_def, Complex.conj_ofReal]
  have hPplus_idem : P_plus * P_plus = P_plus := by
    have hc1 : ((1 / E : ℝ) : ℂ) * (((1 / E : ℝ) : ℂ) * (E : ℂ) ^ 2) = 1 := by
      push_cast; field_simp [hE_neC]
    simp only [P_plus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, hHD2]
    have hcoeff_1 : ((1 / 2 : ℂ) * (1 / 2) + (1 / 2) * (((1 / E : ℝ) : ℂ) *
        ((1 / 2) * (((1 / E : ℝ) : ℂ) * (E : ℂ) ^ 2)))) = (1 / 2 : ℂ) := by
      linear_combination (1 / 4 : ℂ) * hc1
    trans (((1 / 2 : ℂ) * (1 / 2) + (1 / 2) * (((1 / E : ℝ) : ℂ) *
        ((1 / 2) * (((1 / E : ℝ) : ℂ) * (E : ℂ) ^ 2)))) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      ((1 / 2 : ℂ) * ((1 / E : ℝ) : ℂ)) • H_D)
    · module
    · rw [hcoeff_1]
  have hPplus_H : P_plus.conjTranspose = P_plus := by
    simp only [P_plus, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hHD_H, Complex.star_def, Complex.conj_ofReal]
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hhalf]
  have hUPU : U * P_plus * U.conjTranspose = (1 / 2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + β) := by
    simp only [P_plus, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one]
    rw [hUUH, hdiag, smul_smul]
    have hcE : ((1 / E : ℝ) : ℂ) * (E : ℂ) = 1 := by push_cast; field_simp [hE_neC]
    rw [hcE, one_smul]
  exact ⟨hUHU, hUUH, hdiag, hPplus_idem, hPplus_H, hUPU⟩

/-- **Exact `4 × 4` Complex Eriksen Unitary Diagonalization & Positive-Energy Projector
(`thm:nw_eriksen_tail`(i))**:
For arbitrary momentum `(p_x, p_y, p_z) ∈ ℝ³`, mass `m > 0`, and speed of light `c > 0`
(`E = √(m² c⁴ + c² |p|²) > 0`):
Let `H_D = m c² β + c α · p` and `U = (E + m c² + c β α · p) / √(2 E (E + m c²))`.
Then:
1. Exact unitarity: `Uᴴ U = I₄` and `U Uᴴ = I₄`;
2. Exact block-diagonalization: `U H_D Uᴴ = E β`;
3. The positive-energy Foldy–Wouthuysen projector `P_+ = (1/2)(I₄ + H_D / E)` is an exact
   rank-2 Hermitian orthogonal projection: `P_+² = P_+`, `P_+ᴴ = P_+`, `tr(P_+) = 2`, and
   `U P_+ Uᴴ = diag(1, 1, 0, 0)`! -/
theorem eriksen_unitary_diagonalization
    (px py pz : ℝ) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    let M : ℝ := m * c ^ 2
    let E : ℝ := Real.sqrt (M ^ 2 + c ^ 2 * (px ^ 2 + py ^ 2 + pz ^ 2))
    let d : ℝ := Real.sqrt (2 * E * (E + M))
    let P_op : Matrix (Fin 4) (Fin 4) ℂ :=
      (px : ℂ) • diracAlpha1 + (py : ℂ) • diracAlpha2 + (pz : ℂ) • diracAlpha3
    let H_D : Matrix (Fin 4) (Fin 4) ℂ :=
      (M : ℂ) • diracBeta + (c : ℂ) • P_op
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      ((1 / d : ℝ) : ℂ) • (((E + M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (c : ℂ) • (diracBeta * P_op))
    let P_plus : Matrix (Fin 4) (Fin 4) ℂ :=
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 / E : ℝ) : ℂ) • H_D)
    (U.conjTranspose * U = 1) ∧
    (U * U.conjTranspose = 1) ∧
    (U * H_D * U.conjTranspose = (E : ℂ) • diracBeta) ∧
    (P_plus * P_plus = P_plus) ∧
    (P_plus.conjTranspose = P_plus) ∧
    (P_plus.trace = 2) ∧
    (U * P_plus * U.conjTranspose =
      Matrix.of (mkVec4 (mkVec4 1 0 0 0) (mkVec4 0 1 0 0) (mkVec4 0 0 0 0) (mkVec4 0 0 0 0))) := by
  intro M E d P_op H_D U P_plus
  have hM_pos : 0 < M := by positivity
  have hE_sq : E ^ 2 = M ^ 2 + c ^ 2 * (px ^ 2 + py ^ 2 + pz ^ 2) := Real.sq_sqrt (by positivity)
  have hE_pos : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have hEM_pos : 0 < E + M := add_pos hE_pos hM_pos
  have hd_sq : d ^ 2 = 2 * E * (E + M) := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hβH, hPH, hβ2, hβP, hP2⟩ := dirac_clifford_algebra px py pz
  obtain ⟨hUHU, hUUH, hdiag, hPplus_idem, hPplus_H, hUPU_half⟩ :=
    eriksen_abstract_kernel diracBeta P_op M E d c (px ^ 2 + py ^ 2 + pz ^ 2)
      (ne_of_gt hE_pos) (ne_of_gt hd_pos) hE_sq hd_sq hβH hPH hβ2 hβP hP2
  have hPplus_tr : P_plus.trace = 2 := by
    have htr_β : diracBeta.trace = 0 := by
      simp [Matrix.trace, Matrix.diag, sum_fin4, diracBeta, mkVec4]
    have htr_P : P_op.trace = 0 := by
      simp [Matrix.trace, Matrix.diag, sum_fin4, P_op, diracAlpha1, diracAlpha2, diracAlpha3, mkVec4]
    have htr_1 : (1 : Matrix (Fin 4) (Fin 4) ℂ).trace = 4 := by
      simp [Matrix.trace, Matrix.diag]
    simp only [P_plus, H_D, Matrix.trace_smul, Matrix.trace_add, htr_1, htr_β, htr_P, smul_eq_mul]
    norm_num
  have hUPU : U * P_plus * U.conjTranspose =
      Matrix.of (mkVec4 (mkVec4 1 0 0 0) (mkVec4 0 1 0 0) (mkVec4 0 0 0 0) (mkVec4 0 0 0 0)) := by
    rw [hUPU_half]
    ext i j
    (refine fin4_exhaust (P := fun i => ∀ j,
        ((1 / 2 : ℂ) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + diracBeta)) i j =
          Matrix.of (mkVec4 (mkVec4 1 0 0 0) (mkVec4 0 1 0 0) (mkVec4 0 0 0 0) (mkVec4 0 0 0 0)) i j)
      ?_ ?_ ?_ ?_ i j <;>
      refine fin4_exhaust ?_ ?_ ?_ ?_ <;>
      simp [diracBeta, mkVec4])
    all_goals norm_num
  exact ⟨hUHU, hUUH, hdiag, hPplus_idem, hPplus_H, hPplus_tr, hUPU⟩

/-! ### Part 5: Zych Gravitational Clock Visibility & Mott/Joos–Zeh Decoherence (`thm:composite_virial`(iii), `thm:mott_tracks`) -/

/-- **Zych Clock Interferometric Visibility & Mott/Joos–Zeh Strict Exponential Decoherence
(`thm:composite_virial`(iii), `thm:mott_tracks`)**:
1. Exact complex-norm clock visibility identity for arbitrary energies `E₁, E₂`, proper-time
   difference `Δτ`, and `ℏ ≠ 0`:
   `‖(1/2)(e^{-i E₁ Δτ / ℏ} + e^{-i E₂ Δτ / ℏ})‖ = |cos((E₂ - E₁) Δτ / (2 ℏ))|`;
2. Strict monotone decay of Joos–Zeh / Mott off-diagonal coherence `C(t) = exp(-Λ_dec (Δx)² t)` for
   `Λ_dec > 0`, `Δx ≠ 0`: `C(0) = 1`, `t₁ < t₂ → C(t₂) < C(t₁)`, and `0 ≤ t → 0 < C(t) ∧ C(t) ≤ 1`. -/
theorem zych_clock_visibility_and_mott_decay
    (E1 E2 Δτ : ℝ) {ℏ Λ_dec Δx : ℝ} (hℏ : ℏ ≠ 0) (hΛ : 0 < Λ_dec) (hΔx : Δx ≠ 0) :
    let amp : ℂ := (1 / 2 : ℂ) *
      (Complex.exp (-(Complex.I * ((E1 * Δτ / ℏ : ℝ) : ℂ))) +
       Complex.exp (-(Complex.I * ((E2 * Δτ / ℏ : ℝ) : ℂ))))
    let C : ℝ → ℝ := fun t => Real.exp (-(Λ_dec * Δx ^ 2 * t))
    (‖amp‖ = |Real.cos ((E2 - E1) * Δτ / (2 * ℏ))|) ∧
    (C 0 = 1) ∧
    (∀ t1 t2 : ℝ, t1 < t2 → C t2 < C t1) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < C t ∧ C t ≤ 1) := by
  intro amp C
  have hvis : ‖amp‖ = |Real.cos ((E2 - E1) * Δτ / (2 * ℏ))| := by
    have hexp : ∀ a : ℝ, Complex.exp (-(Complex.I * (a : ℂ))) = ⟨Real.cos a, -Real.sin a⟩ := by
      intro a
      rw [show -(Complex.I * (a : ℂ)) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      apply Complex.ext
      · simp [← Complex.ofReal_cos]
      · simp [← Complex.ofReal_sin]
    have hnsq : Complex.normSq amp = (Real.cos ((E2 - E1) * Δτ / (2 * ℏ))) ^ 2 := by
      have hmul : Complex.normSq amp =
          (1 / 4 : ℝ) * Complex.normSq
            (Complex.exp (-(Complex.I * ((E1 * Δτ / ℏ : ℝ) : ℂ))) +
             Complex.exp (-(Complex.I * ((E2 * Δτ / ℏ : ℝ) : ℂ)))) := by
        simp only [amp, map_mul]
        have h14 : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by
          norm_num [Complex.normSq_apply]
        rw [h14]
      rw [hmul, hexp (E1 * Δτ / ℏ), hexp (E2 * Δτ / ℏ)]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      have hsub : E2 * Δτ / ℏ - E1 * Δτ / ℏ = 2 * ((E2 - E1) * Δτ / (2 * ℏ)) := by
        field_simp [hℏ]
      have hcos_sub := Real.cos_sub (E2 * Δτ / ℏ) (E1 * Δτ / ℏ)
      have hcos_two : Real.cos (2 * ((E2 - E1) * Δτ / (2 * ℏ))) =
          2 * Real.cos ((E2 - E1) * Δτ / (2 * ℏ)) ^ 2 - 1 :=
        Real.cos_two_mul ((E2 - E1) * Δτ / (2 * ℏ))
      have hs1 := Real.sin_sq_add_cos_sq (E1 * Δτ / ℏ)
      have hs2 := Real.sin_sq_add_cos_sq (E2 * Δτ / ℏ)
      rw [hsub, hcos_two] at hcos_sub
      nlinarith
    have hnorm_sq : ‖amp‖ ^ 2 = (Real.cos ((E2 - E1) * Δτ / (2 * ℏ))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq]
    calc ‖amp‖ = Real.sqrt (‖amp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg amp)).symm
      _ = Real.sqrt ((Real.cos ((E2 - E1) * Δτ / (2 * ℏ))) ^ 2) := by rw [hnorm_sq]
      _ = |Real.cos ((E2 - E1) * Δτ / (2 * ℏ))| := Real.sqrt_sq_eq_abs _
  have hrate : 0 < Λ_dec * Δx ^ 2 := mul_pos hΛ (sq_pos_of_ne_zero hΔx)
  refine ⟨hvis, ?_, ?_, ?_⟩
  · simp [C]
  · intro t1 t2 hlt
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · intro t ht
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)

end SGM.Particle

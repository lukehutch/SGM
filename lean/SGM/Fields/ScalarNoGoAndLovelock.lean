import SGM.Algebra.QuaternionSpinor
import SGM.Basic.Dimensions
import SGM.Operators.CInverseSeries
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Scalar-Gravity No-Go Theorems, 4D Lovelock Uniqueness, Biquaternionic Maxwell Invariants,
# Local Rindler-Unruh-Clausius Thermodynamics, and Sakharov UV Scaling
(Dynamical Field Equations: `papers/sgm_fields.tex` — `thm:matter_nogo`, `thm:scalar_nogo`, `cor:spin2_necessity`,
`lem:biq_em_invariants`, `cor:poynting_sgm_balance`, `lem:rindler_clausius`, `thm:bandwidth_einstein`,
`prop:uv_audit`)

Formalizes:
1. **Pure Scalar-Gravity Obstructions, Operator Jacobi, & 4D Lovelock Uniqueness (`thm:matter_nogo`,
   `thm:scalar_nogo`, `cor:spin2_necessity`)**:
   - Exact associative-ring operator Jacobi identity `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`
     underwriting 4D spin-gauge / Riemannian Bianchi identities (`thm:matter_nogo`(i)).
   - Exact static isotropic optical refractive index `n_opt = W / α` and null-cone speed.
   - Nordström II conformally flat scalar gravity (`W = α`, `γ_PPN = -1`, `β_PPN = 1/2`): exact
     unit refractive index `n_opt = 1`, zero null-geodesic light deflection, zero Shapiro delay,
     wrong-sign geodetic precession `-1/2` (vs GR `+3/2`), wrong-sign perihelion factor `-1/6`,
     exact Strong Equivalence Principle Nordtvedt vanishing `η_N = 4β - γ - 3 = 0` (zero 1.5PN
     dipole radiation), and exact `(-,+,+,+)` curvature trace `R = -6 α⁻³ □_η α = +(24π G / c⁴) T`.
   - Static-lapse-only flat-space scalar gravity (`W = 1`, `γ_PPN = 0`): exactly `1/2` of GR
     light deflection, `1/2` of GR Shapiro delay, and `1/3` of GR geodetic precession (`1/2` vs `3/2`).
   - Exact 1PN matching theorem: light deflection, Shapiro delay, geodetic precession, and
     isotropic Schwarzschild product `α W = 1 + O((Φ/c²)²)` each uniquely require `γ_PPN = 1`,
     and perihelion precession (or SEP `η_N = 0`) then uniquely requires `β_PPN = 1`.
   - Matter-only variational obstruction (`δS_matter / δg = 0 ⟹ T = 0`) and conformal scalar
     trace-coupling obstruction (traceless EM stress-energy cannot source conformal scalar gravity).
   - **4D Lovelock Algebraic Uniqueness & Higher-Order Vanishing**:
     (a) Pigeonhole vanishing of every 5-index alternating tensor on `Fin 4` (vanishing of the 4D
     Gauss–Bonnet and all higher Lovelock tensors `H^{(k ≥ 2)}_{μν} ≡ 0` in `D = 4`);
     (b) Genuine `HasDerivAt` + `is_const_of_deriv_eq_zero` contracted-Bianchi uniqueness showing
     that divergence-freedom of `a R_{μν} + b R g_{μν} + Λ(x) g_{μν}` across smooth curvature
     profiles uniquely fixes `b = -a/2` and constant `Λ(x) ≡ Λ₀` (`a G_{μν} + Λ₀ g_{μν}`).
   - Exact nonlinear spherical Schwarzschild vacuum closure (`G_tt = 0`, `G_rr = 0`) and Komar–Gauss
     radial flux constancy `4π r² ((1/2) A'(r)) = 2π R_s` via `HasDerivAt`.
2. **Biquaternionic Maxwell Algebra (`ℂ ⊗_ℝ ℍ`) & Electromagnetic Stress-Energy (`lem:biq_em_invariants`,
   `cor:poynting_sgm_balance`)**:
   - Complexified quaternions `Biquat := Quaternion ℂ` with quaternionic reversion `qConj`,
     complex conjugation `cConj`, and Hermitian conjugation `hConj`.
   - Riemann--Silberstein biquaternion `F = (E + i_c c B) · e`: exact complex scalar square
     `F² = -(F * qConj F) = -(|E|² - c²|B|²) - 2 i_c c (E·B) = (c²/2)(F_{μν} F^{μν} - i_c F_{μν} F̃^{μν})`
     (in `(-,+,+,+)` with `ε^{0123} = -1`), yielding the unique lowest-order Lorentz-invariant
     Maxwell Lagrangian `ℒ_EM = (ε₀/2) Re((F * qConj F).re)`.
   - Exact Hermitian energy-momentum product `(ε₀/2) (F * hConj F) = u_EM + i_c (S_Poynting / c)·e`.
   - Exact `SL(2, ℂ)` Lorentz invariance (`F' = L * F * qConj L` with `L * qConj L = 1` preserves
     pure-vector character, `F²`, `|E|² - c²|B|²`, and `E·B`, verified for rotations and boosts).
   - 4D electromagnetic stress-energy tensor: symmetry, exact 4D tracelessness
     `-T₀₀ + T₁₁ + T₂₂ + T₃₃ = 0`, Poynting energy balance `∂_t u + ∇·S = -J·E`, and
     Lorentz-force momentum balance `∂_t g_i + ∂_j σ_{ij} = -(ρ E_i + (J × B)_i)`.
3. **Local Rindler-Unruh-Clausius Thermodynamics & Null-Cone Uniqueness (`lem:rindler_clausius`,
   `thm:bandwidth_einstein`)**:
   - Unruh temperature `T_U = ℏ a / (2π c k_B)` and Bekenstein--Hawking horizon entropy
     `δS_H = (k_B c³ / (4 ℏ G)) δA` in `δQ = T_U δS_H`: exact simultaneous cancellation of
     `ℏ`, `k_B`, and proper acceleration `a` to recover `8π G / c⁴`.
   - Exact 4D Minkowski null-cone tensor uniqueness: any symmetric `4×4` matrix vanishing on
     every null vector `-(k₀)² + k₁² + k₂² + k₃² = 0` is a scalar multiple `f · η`.
   - Genuine smooth contracted-Bianchi integration (`HasDerivAt` + `is_const_of_deriv_eq_zero`)
     fixing `∃ Λ : ℝ, ∀ t, f t = -(1/2) R(t) + Λ`, recovering Einstein's equations with a global
     cosmological integration constant `Λ`.
4. **Sakharov / Seeley--DeWitt Heat-Kernel UV Scaling & Dimensional Audit (`prop:uv_audit`)**:
   - Exact dimensional check `[ℏ Λ_UV² / c³] = [G⁻¹]` via `SGM.Basic.DimVec`.
   - Cancellation of `ℏ` in `ℓ_P² Λ_UV² = 1 / κ₂` while `G_ind = c³ / (κ₂ ℏ Λ_UV²)` scales as `ℏ⁻¹`.
-/

namespace SGM.Fields

open SGM.Algebra SGM.Basic SGM.Operators

/-! ### Part 1: Pure Scalar-Gravity Obstructions & 1PN PPN Uniqueness -/

/-- PPN light-deflection angle `Δθ(γ) = ((1 + γ)/2) · (4 G M / (b c²))` around a mass `M`
at impact parameter `b`. -/
noncomputable def ppnLightDeflection (γ G M b c : ℝ) : ℝ :=
  ((1 + γ) / 2) * (4 * G * M / (b * c ^ 2))

/-- PPN Shapiro time-delay factor `(1 + γ) / 2` (unity in GR). -/
noncomputable def ppnShapiroFactor (γ : ℝ) : ℝ := (1 + γ) / 2

/-- PPN de Sitter geodetic precession coefficient `γ + 1/2` (equals `3/2` in GR;
cf. `SGM.Operators.geodetic_ppn_coefficient`). -/
noncomputable def ppnGeodeticCoeff (γ : ℝ) : ℝ := γ + 1 / 2

/-- PPN perihelion precession factor `(2 + 2γ - β) / 3` (unity in GR). -/
noncomputable def ppnPerihelionFactor (γ β : ℝ) : ℝ := (2 + 2 * γ - β) / 3

/-- Exact static isotropic optical refractive index `n_opt = W / α` from the null-cone condition
`-α² c² dt² + W² |dx|² = 0`. -/
noncomputable def opticalRefractiveIndex (α W : ℝ) : ℝ := W / α

/-- **Nordström Conformally Flat Scalar Gravity Obstruction (`W = α`, `γ_PPN = -1`)**:
1. Exact conformal invariance of the null cone: `W = α ≠ 0` forces `n_opt = 1` identically and
   coordinate light speed `c_coord = c` to all orders in `α`.
2. Zero 1PN light deflection: `Δθ(-1) = 0`.
3. Zero Shapiro time-delay coefficient: `(1 + (-1))/2 = 0`.
4. Wrong-sign geodetic precession coefficient: `-1/2` (vs GR `+3/2`, opposite sign).
5. Wrong-sign perihelion factor for Nordström's nonlinear theory (`γ = -1, β = 1/2`): `-1/6`. -/
theorem nordstrom_scalar_gravity_obstruction
    {α G M b c : ℝ} (hα : α ≠ 0) :
    (opticalRefractiveIndex α α = 1) ∧
    (∀ dt dx2 : ℝ, -α ^ 2 * c ^ 2 * dt ^ 2 + α ^ 2 * dx2 = 0 ↔ dx2 = c ^ 2 * dt ^ 2) ∧
    (ppnLightDeflection (-1) G M b c = 0) ∧
    (ppnShapiroFactor (-1) = 0) ∧
    (ppnGeodeticCoeff (-1) = -1 / 2) ∧
    (ppnPerihelionFactor (-1) (1 / 2) = -1 / 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold opticalRefractiveIndex
    exact div_self hα
  · intro dt dx2
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    constructor
    · intro h
      have hfac : α ^ 2 * (dx2 - c ^ 2 * dt ^ 2) = 0 := by linarith
      have hsub : dx2 - c ^ 2 * dt ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hα2
      linarith
    · intro h
      rw [h]; ring
  · unfold ppnLightDeflection; ring
  · unfold ppnShapiroFactor; norm_num
  · unfold ppnGeodeticCoeff; norm_num
  · unfold ppnPerihelionFactor; norm_num

/-- **Nordström II Sign & Weak-Field PPN Curvature-Trace Identity (`thm:scalar_nogo`, `(-,+,+,+)`)**:
In signature `(-, +, +, +)`:
1. For conformally flat `g_{μν} = α² η_{μν}` (`R = -6 α⁻³ □_η α`), Nordström's second field
   equation `□_η α = -(4π G / c⁴) α³ T` is equivalent to `R = +(24π G / c⁴) T`;
2. On static pressureless dust (`T = -ρ_m c²`), `-(4π G / c⁴) T = +(4π G / c²) ρ_m`, matching
   the Newtonian Poisson law `∇² α = (4π G / c²) ρ_m`;
3. The weak-field 1PN Ricci scalar `R_PPN = (4 γ_PPN - 2) (∇² Φ_g / c²)` with `∇² Φ_g = 4π G ρ_m`
   reproduces GR's trace `-(8π G / c⁴) T` at `γ_PPN = +1` and Nordström's `+(24π G / c⁴) T` at
   `γ_PPN = -1`! -/
theorem nordstrom_ricci_sign_and_weak_field_trace
    {α G c T ρ_m boxAlpha : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) :
    let R_conf := -6 * α⁻¹ ^ 3 * boxAlpha
    (boxAlpha = -(4 * Real.pi * G / c ^ 4) * α ^ 3 * T →
      R_conf = (24 * Real.pi * G / c ^ 4) * T) ∧
    (-(4 * Real.pi * G / c ^ 4) * (-ρ_m * c ^ 2) = (4 * Real.pi * G / c ^ 2) * ρ_m) ∧
    ((4 * (1 : ℝ) - 2) * (4 * Real.pi * G * ρ_m / c ^ 2) =
      -(8 * Real.pi * G / c ^ 4) * (-ρ_m * c ^ 2)) ∧
    ((4 * (-1 : ℝ) - 2) * (4 * Real.pi * G * ρ_m / c ^ 2) =
      (24 * Real.pi * G / c ^ 4) * (-ρ_m * c ^ 2)) := by
  intro R_conf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbox
    simp only [R_conf, hbox]
    field_simp [hα, hc]
    ring
  · field_simp [hc]
  · field_simp [hc]; ring
  · field_simp [hc]; ring

/-- **Static-Lapse-Only Flat-Space Scalar Gravity Obstruction (`W = 1`, `γ_PPN = 0`)**:
Setting `W = 1` (`ds² = -α² c² dt² + |dx|²`) yields `γ_PPN = 0`, which gives:
1. Exact optical index `n_opt = α⁻¹` (half the GR refractive excess at 1PN).
2. Light deflection equals exactly `1/2` of the GR value `4GM/(bc²)`.
3. Shapiro time-delay factor equals exactly `1/2` of GR.
4. Geodetic precession coefficient equals `1/2` (pure Thomas precession, `1/3` of GR's `3/2`),
   matching `SGM.Operators.geodetic_ppn_coefficient` at `γ_PPN = 0`. -/
theorem static_lapse_only_obstruction {α G M b c m Φ_g : ℝ}
    (hm : m ≠ 0) (hc : c ≠ 0) (hΦ : Φ_g ≠ 0) :
    (opticalRefractiveIndex α 1 = α⁻¹) ∧
    (ppnLightDeflection 0 G M b c = (1 / 2 : ℝ) * ppnLightDeflection 1 G M b c) ∧
    (ppnShapiroFactor 0 = 1 / 2) ∧
    (ppnGeodeticCoeff 0 = 1 / 2) ∧
    (ppnGeodeticCoeff 0 = (1 / 3 : ℝ) * ppnGeodeticCoeff 1) ∧
    ((m * Φ_g - 2 * m * c ^ 2 * (-(0 : ℝ) * Φ_g / c ^ 2)) / (2 * m * Φ_g) = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [opticalRefractiveIndex]
  · unfold ppnLightDeflection; ring
  · unfold ppnShapiroFactor; norm_num
  · unfold ppnGeodeticCoeff; norm_num
  · unfold ppnGeodeticCoeff; norm_num
  · have hgeo := (geodetic_ppn_coefficient (m := m) (c := c) (Φ_g := Φ_g) (γ_PPN := 0) hm hc).2
    rcases hgeo with hval | h0
    · simpa using hval
    · exact absurd h0 hΦ

/-- **1PN Metric Optical-Index Expansion Identity**:
For `α = 1 + ε` and `W = 1 - γ ε` (`ε = Φ/c²`, `1 + ε ≠ 0`),
`n_opt = W / α = 1 - (1 + γ) ε + (1 + γ) ε² / (1 + ε)` and
`α * W = 1 + (1 - γ) ε - γ ε²`. -/
theorem ppn_optical_index_and_product {ε γ : ℝ} (h1 : 1 + ε ≠ 0) :
    let α := 1 + ε
    let W := 1 - γ * ε
    (opticalRefractiveIndex α W = 1 - (1 + γ) * ε + (1 + γ) * ε ^ 2 / (1 + ε)) ∧
    (α * W = 1 + (1 - γ) * ε - γ * ε ^ 2) := by
  intro α W
  refine ⟨?_, ?_⟩
  · unfold opticalRefractiveIndex
    simp only [α, W]
    field_simp [h1]
    ring
  · simp only [α, W]; ring

/-- **1PN PPN Uniqueness Theorem (`γ_PPN = 1`, `β_PPN = 1`)**:
Each of the following conditions independently forces `γ = 1`:
1. Light deflection matches GR (`G M / (b c²) ≠ 0`);
2. Shapiro time delay matches GR (`(1 + γ)/2 = 1`);
3. Geodetic precession matches GR (`γ + 1/2 = 3/2`);
4. First-order `α W = 1 + O(ε²)` (isotropic Schwarzschild spatial curvature `W = α⁻¹ + O(ε²)`).
Moreover, once `γ = 1`, matching the GR perihelion precession uniquely forces `β = 1`. -/
theorem ppn_1pn_uniqueness {γ β G M b c : ℝ}
    (hG : G ≠ 0) (hM : M ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (ppnLightDeflection γ G M b c = ppnLightDeflection 1 G M b c ↔ γ = 1) ∧
    (ppnShapiroFactor γ = 1 ↔ γ = 1) ∧
    (ppnGeodeticCoeff γ = 3 / 2 ↔ γ = 1) ∧
    ((1 - γ = 0) ↔ γ = 1) ∧
    (γ = 1 → (ppnPerihelionFactor γ β = 1 ↔ β = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ppnLightDeflection
    have hpref : 4 * G * M / (b * c ^ 2) ≠ 0 := by
      apply div_ne_zero
      · exact mul_ne_zero (mul_ne_zero (by norm_num) hG) hM
      · exact mul_ne_zero hb (pow_ne_zero 2 hc)
    constructor
    · intro h
      have hmul : ((1 + γ) / 2 - (1 + 1) / 2) * (4 * G * M / (b * c ^ 2)) = 0 := by linarith
      have h0 : (1 + γ) / 2 - (1 + 1) / 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hpref
      linarith
    · intro h; rw [h]
  · unfold ppnShapiroFactor; constructor <;> intro h <;> linarith
  · unfold ppnGeodeticCoeff; constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro hγ
    unfold ppnPerihelionFactor
    rw [hγ]
    constructor <;> intro h <;> linarith

/-- **Matter-Only Variational Obstruction**:
If a field theory has no independent gravitational field action (`E_{μν} = 0`), then stationarity
of `S_matter[g]` (`δS_matter / δg^{μν} = -(√(-g)/2) T_{μν} = 0` with `√(-g) > 0`) forces
`T_{μν} = 0` identically; non-trivial sourcing requires an added field-sector tensor `E_{μν}`. -/
theorem matter_only_variation_obstruction {sqrtNegG : ℝ} (hvol : 0 < sqrtNegG)
    (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hStat : ∀ μ ν, -(sqrtNegG / 2) * T μ ν = 0) :
    T = 0 := by
  ext μ ν
  have hc : -(sqrtNegG / 2) ≠ 0 := by linarith
  exact (mul_eq_zero.mp (hStat μ ν)).resolve_left hc

/-- **Conformal Scalar Trace-Coupling Obstruction**:
Under a Weyl/conformal metric variation `δg_{μν} = 2 φ δφ · η_{μν}`, the matter variation
`-(1/2) ∑_{μ,ν} T^{μν} δg_{μν}` couples solely to the 4D trace `T = ∑_{μ,ν} η_{μν} T^{μν}`.
Hence any traceless source (`T = 0`, such as the 4D electromagnetic field) decouples identically
from conformal scalar gravity! -/
theorem conformal_scalar_couples_only_to_trace
    (T : Matrix (Fin 4) (Fin 4) ℝ) (φ δφ : ℝ) :
    let η : Fin 4 → Fin 4 → ℝ := fun μ ν => if μ = ν then (if μ = 0 then -1 else 1) else 0
    (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, T μ ν * (2 * φ * δφ * η μ ν)) =
      -(φ * δφ) * (-T 0 0 + T 1 1 + T 2 2 + T 3 3) := by
  intro η
  simp only [η, Fin.sum_univ_four]
  norm_num
  ring

/-- **Associative-Ring Operator Jacobi Identity (`thm:matter_nogo`(i))**:
For ANY three operators `A, B, C` in an associative ring `R` (in particular, 4D spin-gauge
covariant derivatives `D_λ, D_μ, D_ν`), the nested commutator `[X, Y] := X * Y - Y * X` obeys
the exact Jacobi identity `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`, which generates both
the homogeneous Maxwell Bianchi identity (`[D_λ, F_{μν}] + cyclic = 0`) and the algebraic/second
Riemannian Bianchi identities without any additional postulate! -/
theorem operator_jacobi_identity {R : Type*} [Ring R] (A B C : R) :
    let comm : R → R → R := fun X Y => X * Y - Y * X
    comm A (comm B C) + comm B (comm C A) + comm C (comm A B) = 0 := by
  intro comm
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

/-- PPN Nordtvedt Strong Equivalence Principle (SEP) violation parameter
`η_N = 4 β - γ - 3` (vanishes identically in GR and in Nordström II!). -/
noncomputable def nordtvedtParam (γ β : ℝ) : ℝ := 4 * β - γ - 3

/-- **Nordström II Strong Equivalence Principle (SEP) & Zero 1.5PN Dipole Audit (`thm:scalar_nogo`)**:
1. Nordström II (`γ = -1, β = 1/2`) obeys the Strong Equivalence Principle identically
   (`η_N = 4(1/2) - (-1) - 3 = 0`), so it emits **zero** 1.5PN scalar dipole radiation (its leading
   gravitational-wave emission is 2.5PN monopole + quadrupole, excluded by binary-pulsar timing
   rate/sign and solar-system light deflection, NOT by 1.5PN dipole emission!);
2. By contrast, a naive `β = 1` conformal model (`γ = -1, β = 1`) violates SEP with `η_N = 2 ≠ 0`;
3. General Relativity (`γ = 1, β = 1`) uniquely satisfies BOTH GR light deflection (`γ = 1`) and
   exact SEP (`η_N = 0 ⟹ β = 1`). -/
theorem nordstrom_sep_and_ppn_audit {γ β G M b c : ℝ}
    (hG : G ≠ 0) (hM : M ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (nordtvedtParam (-1) (1 / 2) = 0) ∧
    (nordtvedtParam (-1) 1 = 2) ∧
    (nordtvedtParam 1 1 = 0) ∧
    ((ppnLightDeflection γ G M b c = ppnLightDeflection 1 G M b c ∧ nordtvedtParam γ β = 0) ↔
      (γ = 1 ∧ β = 1)) := by
  refine ⟨by unfold nordtvedtParam; norm_num, by unfold nordtvedtParam; norm_num,
    by unfold nordtvedtParam; norm_num, ?_⟩
  have h1 := (ppn_1pn_uniqueness (γ := γ) (β := β) hG hM hb hc).1
  constructor
  · rintro ⟨hdefl, hsep⟩
    have hγ : γ = 1 := h1.mp hdefl
    refine ⟨hγ, ?_⟩
    unfold nordtvedtParam at hsep
    linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by unfold nordtvedtParam; norm_num⟩

/-- **4D Lovelock Algebraic Uniqueness & Higher-Order Vanishing (`cor:spin2_necessity`)**:
Formalizes the two structural pillars of Lovelock's theorem in `D = 4` spacetime dimensions:
1. **Pigeonhole vanishing of all higher Lovelock tensors (`k ≥ 2`) in `4D`**: Every index tuple
   `idx : Fin 5 → Fin 4` has a repeated coordinate (`∃ a ≠ b, idx a = idx b`), so EVERY
   alternating 5-tensor `Ω : (Fin 5 → Fin 4) → ℝ` vanishes identically (`Ω = 0`). Hence the 4D
   Gauss–Bonnet (`k = 2`, built from `δ^{αβγδε}_{μνρστ}`) and all higher Lovelock tensors vanish
   identically in 4D, leaving only zeroth-order (`g_{μν}`) and linear-in-curvature tensors;
2. **Smooth contracted-Bianchi uniqueness of `a G_{μν} + Λ₀ g_{μν}`**: Among all symmetric
   combinations `E_{μν} = a R_{μν} + b R g_{μν} + Λ(x) g_{μν}` whose contracted divergence
   `a (1/2 R') + b R' + Λ' = 0` vanishes identically for EVERY differentiable Ricci-scalar profile
   `R_sc : ℝ → ℝ`, Mathlib's `is_const_of_deriv_eq_zero` uniquely forces:
   - `b = -(a / 2)` (so `a R_{μν} + b R g_{μν} = a (R_{μν} - (1/2) R g_{μν}) = a G_{μν}`), AND
   - `∃ Λ₀ : ℝ, ∀ t : ℝ, Λ t = Λ₀` (strictly constant cosmological term `Λ₀`)! -/
theorem lovelock_4d_uniqueness_and_higher_vanishing
    {a b : ℝ} {Λ dΛ : ℝ → ℝ}
    (hΛ : ∀ t, HasDerivAt Λ (dΛ t) t)
    (hDivFree : ∀ (R_sc dR_sc : ℝ → ℝ), (∀ t, HasDerivAt R_sc (dR_sc t) t) →
      ∀ t, a * ((1 / 2 : ℝ) * dR_sc t) + b * dR_sc t + dΛ t = 0) :
    (∀ idx : Fin 5 → Fin 4, ∃ i j : Fin 5, i ≠ j ∧ idx i = idx j) ∧
    (∀ (Ω : (Fin 5 → Fin 4) → ℝ),
      (∀ idx (i j : Fin 5), i ≠ j → idx i = idx j → Ω idx = 0) → ∀ idx, Ω idx = 0) ∧
    (b = -(a / 2)) ∧
    (∃ Λ₀ : ℝ, ∀ t : ℝ, Λ t = Λ₀) := by
  have hPig : ∀ idx : Fin 5 → Fin 4, ∃ i j : Fin 5, i ≠ j ∧ idx i = idx j := by
    intro idx
    exact Fintype.exists_ne_map_eq_of_card_lt idx (by decide)
  have hAlt : ∀ (Ω : (Fin 5 → Fin 4) → ℝ),
      (∀ idx (i j : Fin 5), i ≠ j → idx i = idx j → Ω idx = 0) → ∀ idx, Ω idx = 0 := by
    intro Ω hΩ idx
    obtain ⟨i, j, hij, heq⟩ := hPig idx
    exact hΩ idx i j hij heq
  -- Test flat-scalar profile `R_sc ≡ 0` (`dR_sc ≡ 0`) to force `dΛ ≡ 0`:
  have hdΛ0 : ∀ t : ℝ, dΛ t = 0 := by
    intro t
    have h0 := hDivFree (fun _ => 0) (fun _ => 0) (fun s => hasDerivAt_const s (0 : ℝ)) t
    linarith
  have hΛ_const : ∃ Λ₀ : ℝ, ∀ t : ℝ, Λ t = Λ₀ := by
    refine ⟨Λ 0, fun t => ?_⟩
    have hdiff : Differentiable ℝ Λ := fun s => (hΛ s).differentiableAt
    have hderiv0 : ∀ s, deriv Λ s = 0 := fun s => by rw [(hΛ s).deriv, hdΛ0 s]
    exact is_const_of_deriv_eq_zero hdiff hderiv0 t 0
  -- Test linear Ricci-scalar profile `R_sc t = t` (`dR_sc ≡ 1`) to uniquely force `b = -a/2`:
  have hb : b = -(a / 2) := by
    have h1 := hDivFree id (fun _ => 1) (fun s => hasDerivAt_id s) 0
    have h0 := hdΛ0 0
    linarith
  exact ⟨hPig, hAlt, hb, hΛ_const⟩

/-- **Exact Nonlinear Spherically Symmetric Schwarzschild Vacuum Closure & Komar–Gauss Flux
(`thm:sgm_closure`)**:
For the exact nonlinear Schwarzschild metric `ds² = -A(r) c² dt² + B(r) dr² + r² dΩ²` with
`A(r) = 1 - R_s / r` and `B(r) = (1 - R_s / r)⁻¹` on the exterior domain `r > R_s > 0`:
1. Exact `HasDerivAt` radial derivatives `A'(r) = R_s / r²`, `A''(r) = -2 R_s / r³`, and
   `B'(r) = -R_s / (r - R_s)²`;
2. Exact vanishing of ALL THREE independent nonlinear spherical Einstein tensor components:
   - `-G^t_t(r) = (1 / (r² B(r)²)) (r B'(r) + B(r) (B(r) - 1)) = 0`,
   - `G^r_r(r) = (1 / (r² A(r) B(r))) (r A'(r) - A(r) (B(r) - 1)) = 0`,
   - `G_θθ(r) = (r² / (4 A(r) B(r))) (2 A''(r) - (A'(r))² / A(r) - A'(r) B'(r) / B(r) + (2 / r) (A'(r) - A(r) B'(r) / B(r))) = 0`
     (and hence `G_φφ = sin²θ · G_θθ = 0`);
3. Exact Komar–Gauss radial flux constancy `4π r² ((1/2) A'(r)) = 2π R_s = 4π G M / c²`,
   independent of sphere radius `r`! -/
theorem schwarzschild_exact_nonlinear_vacuum_and_komar
    {Rs r : ℝ} (hr : Rs < r) (hRs : 0 < Rs) :
    let A : ℝ → ℝ := fun x => 1 - Rs / x
    let B : ℝ → ℝ := fun x => (1 - Rs / x)⁻¹
    let dAFn : ℝ → ℝ := fun x => Rs / x ^ 2
    let dA : ℝ := Rs / r ^ 2
    let ddA : ℝ := -(2 * Rs / r ^ 3)
    let dB : ℝ := -(Rs / (r - Rs) ^ 2)
    (HasDerivAt A dA r) ∧
    (HasDerivAt dAFn ddA r) ∧
    (HasDerivAt B dB r) ∧
    ((1 / (r ^ 2 * (B r) ^ 2)) * (r * dB + B r * (B r - 1)) = 0) ∧
    ((1 / (r ^ 2 * A r * B r)) * (r * dA - A r * (B r - 1)) = 0) ∧
    ((r ^ 2 / (4 * A r * B r)) *
      (2 * ddA - dA ^ 2 / A r - dA * dB / B r + (2 / r) * (dA - A r * dB / B r)) = 0) ∧
    (4 * Real.pi * r ^ 2 * ((1 / 2 : ℝ) * dA) = 2 * Real.pi * Rs) := by
  intro A B dAFn dA ddA dB
  have hr_pos : 0 < r := lt_trans hRs hr
  have hr0 : r ≠ 0 := ne_of_gt hr_pos
  have hrmRs : r - Rs ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hAr_eq : A r = (r - Rs) / r := by simp only [A]; field_simp [hr0]
  have hAr0 : A r ≠ 0 := by rw [hAr_eq]; exact div_ne_zero hrmRs hr0
  have hdA : HasDerivAt A dA r := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr0
    have hdiv : HasDerivAt (fun x : ℝ => Rs / x) (Rs * (-(r ^ 2)⁻¹)) r := by
      simpa only [div_eq_mul_inv] using hinv.const_mul Rs
    have hsub := (hasDerivAt_const r (1 : ℝ)).sub hdiv
    convert hsub using 1
    simp only [dA]; field_simp [hr0]; ring
  have hddA : HasDerivAt dAFn ddA r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      hsq.inv (pow_ne_zero 2 hr0)
    have hmul := hinv.const_mul Rs
    have hfeq : dAFn = fun x => Rs * (x ^ 2)⁻¹ := by
      funext x; simp only [dAFn, div_eq_mul_inv]
    rw [hfeq]
    exact hmul.congr_deriv (by simp only [ddA]; field_simp [hr0])
  have hdB : HasDerivAt B dB r := by
    have hinvA : HasDerivAt (fun x : ℝ => (A x)⁻¹) (-dA / (A r) ^ 2) r := hdA.inv hAr0
    convert hinvA using 1
    rw [hAr_eq]
    simp only [dA, dB]
    field_simp [hr0, hrmRs]
  have hBr : B r = r / (r - Rs) := by simp only [B]; field_simp [hr0, hrmRs]
  refine ⟨hdA, hddA, hdB, ?_, ?_, ?_, ?_⟩
  · rw [hBr]
    simp only [dB]
    field_simp [hr0, hrmRs]
    ring
  · rw [hAr_eq, hBr]
    simp only [dA]
    field_simp [hr0, hrmRs]
    ring
  · rw [hAr_eq, hBr]
    simp only [dA, ddA, dB]
    field_simp [hr0, hrmRs]
    ring
  · simp only [dA]
    field_simp [hr0]
    ring

/-! ### Part 2: Biquaternions (`ℂ ⊗_ℝ ℍ`), Maxwell Invariants, `SL(2, ℂ)` Invariance & Stress-Energy -/

/-- Complexified quaternions (biquaternions) `ℂ ⊗_ℝ ℍ`, inheriting the full associative `ℂ`-algebra
and `Ring` structure from Mathlib's `Quaternion ℂ`. -/
abbrev Biquat := Quaternion ℂ

/-- Quaternionic reversion (spatial conjugation) `q̄ = z₀ - z₁ e₁ - z₂ e₂ - z₃ e₃`,
leaving `i_c ∈ ℂ` invariant while flipping `e_k ↦ -e_k`. -/
def qConj (z : Biquat) : Biquat := ⟨z.re, -z.imI, -z.imJ, -z.imK⟩

/-- Complex conjugation `z* = z₀* + z₁* e₁ + z₂* e₂ + z₃* e₃`,
flipping `i_c ↦ -i_c` while leaving `e_k` invariant. -/
def cConj (z : Biquat) : Biquat :=
  ⟨starRingEnd ℂ z.re, starRingEnd ℂ z.imI, starRingEnd ℂ z.imJ, starRingEnd ℂ z.imK⟩

/-- Hermitian conjugation `z† = (z*)̄ = z₀* - z₁* e₁ - z₂* e₂ - z₃* e₃`. -/
def hConj (z : Biquat) : Biquat := qConj (cConj z)

/-- Embed a complex 3-vector `v : Fin 3 → ℂ` as a pure-vector biquaternion `v · e`. -/
def bivec (v : Fin 3 → ℂ) : Biquat := ⟨0, v 0, v 1, v 2⟩

/-- The Riemann--Silberstein biquaternion `F = (E + i_c c B) · e` in SI units. -/
def maxwellBiquat (c : ℝ) (E B : Fin 3 → ℝ) : Biquat :=
  bivec fun k => (E k : ℂ) + Complex.I * ((c * B k : ℝ) : ℂ)

theorem qConj_mul (a b : Biquat) : qConj (a * b) = qConj b * qConj a := by
  ext <;> simp [qConj] <;> ring

theorem qConj_qConj (z : Biquat) : qConj (qConj z) = z := by
  ext <;> simp [qConj]

theorem hConj_mul (a b : Biquat) : hConj (a * b) = hConj b * hConj a := by
  ext <;> simp [hConj, qConj, cConj] <;> ring

/-- Complex scalar product identity for pure-vector biquaternions:
`F * qConj F = -(F * F) = (F₁² + F₂² + F₃²) · 1` (all imaginary quaternion components vanish). -/
theorem bivec_mul_qConj (v : Fin 3 → ℂ) :
    bivec v * qConj (bivec v) = ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2, 0, 0, 0⟩ ∧
    bivec v * bivec v = ⟨-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2), 0, 0, 0⟩ := by
  constructor <;> (ext <;> simp [bivec, qConj] <;> ring)

/-- **Biquaternionic Maxwell Field Invariants & Lagrangian**:
For `F = (E + i_c c B) · e`:
1. `Re((F * qConj F).re) = -Re((F²).re) = |E|² - c² |B|²` (Lorentz-scalar Lagrangian invariant);
2. `Im((F * qConj F).re) = -Im((F²).re) = 2 c (E · B)` (Lorentz-pseudoscalar invariant);
3. All vector parts `(F * qConj F).imI/J/K` vanish identically;
4. `(ε₀ / 2) Re((F * qConj F).re) = (1/2) (ε₀ |E|² - (1/μ₀) |B|²)` when `ε₀ μ₀ c² = 1`. -/
theorem maxwell_biquat_invariants {ε₀ μ₀ c : ℝ} (hμ : μ₀ ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (E B : Fin 3 → ℝ) :
    let F := maxwellBiquat c E B
    let E2 := E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2
    let B2 := B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2
    let EdotB := E 0 * B 0 + E 1 * B 1 + E 2 * B 2
    ((F * qConj F).re.re = E2 - c ^ 2 * B2) ∧
    ((F * qConj F).re.im = 2 * c * EdotB) ∧
    ((F * F).re.re = -(E2 - c ^ 2 * B2)) ∧
    ((F * F).re.im = -(2 * c * EdotB)) ∧
    ((F * qConj F).imI = 0 ∧ (F * qConj F).imJ = 0 ∧ (F * qConj F).imK = 0) ∧
    ((ε₀ / 2) * (F * qConj F).re.re = (1 / 2 : ℝ) * (ε₀ * E2 - (1 / μ₀) * B2)) := by
  intro F E2 B2 EdotB
  have hre : (F * qConj F).re.re = E2 - c ^ 2 * B2 := by
    simp [F, maxwellBiquat, bivec, qConj, E2, B2]; ring
  have him : (F * qConj F).re.im = 2 * c * EdotB := by
    simp [F, maxwellBiquat, bivec, qConj, EdotB]; ring
  have hre2 : (F * F).re.re = -(E2 - c ^ 2 * B2) := by
    simp [F, maxwellBiquat, bivec, E2, B2]; ring
  have him2 : (F * F).re.im = -(2 * c * EdotB) := by
    simp [F, maxwellBiquat, bivec, EdotB]; ring
  refine ⟨hre, him, hre2, him2, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [F, maxwellBiquat, bivec, qConj] <;> ring
  · rw [hre]
    have hεc2 : ε₀ * c ^ 2 = 1 / μ₀ := by
      field_simp [hμ]; linarith
    calc (ε₀ / 2) * (E2 - c ^ 2 * B2)
        = (1 / 2 : ℝ) * (ε₀ * E2 - (ε₀ * c ^ 2) * B2) := by ring
      _ = (1 / 2 : ℝ) * (ε₀ * E2 - (1 / μ₀) * B2) := by rw [hεc2]

/-- **4D Faraday Tensor & Hodge-Dual Invariant Match (`lem:biq_em_invariants`, `ε^{0123} = -1`)**:
In signature `(-, +, +, +)` with `ε_{0123} = +1`, `ε^{0123} = -1`, `F_{0k} = -E_k / c`,
`F_{23} = B₁, F_{31} = B₂, F_{12} = B₃`, contravariant `F^{μν} = (η F η)_{μν}`, and dual
`F̃^{μν} = (1/2) ε^{μνρσ} F_{ρσ}`:
1. `F_{μν} F^{μν} = -(2 / c²) (|E|² - c² |B|²)`;
2. `F_{μν} F̃^{μν} = +(4 / c) (E · B)`;
3. `(maxwellBiquat c E B)²` has scalar component `(c² / 2) (F_{μν} F^{μν} - i_c F_{μν} F̃^{μν})`
   (exact relative minus sign for `ε^{0123} = -1`!). -/
theorem maxwell_biquat_matches_4d_dual_invariants {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    let F_cov : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0,       -E 0 / c, -E 1 / c, -E 2 / c;
         E 0 / c,  0,        B 2,     -B 1;
         E 1 / c, -B 2,      0,        B 0;
         E 2 / c,  B 1,     -B 0,      0]
    let F_con : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0,        E 0 / c,  E 1 / c,  E 2 / c;
        -E 0 / c,  0,        B 2,     -B 1;
        -E 1 / c, -B 2,      0,        B 0;
        -E 2 / c,  B 1,     -B 0,      0]
    let F_dual : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0,       -B 0,     -B 1,     -B 2;
         B 0,      0,        E 2 / c, -E 1 / c;
         B 1,     -E 2 / c,  0,        E 0 / c;
         B 2,      E 1 / c, -E 0 / c,  0]
    let FF := ∑ μ : Fin 4, ∑ ν : Fin 4, F_cov μ ν * F_con μ ν
    let FFdual := ∑ μ : Fin 4, ∑ ν : Fin 4, F_cov μ ν * F_dual μ ν
    let F := maxwellBiquat c E B
    (F_cov.transpose = -F_cov) ∧
    (FF = -(2 / c ^ 2) * ((E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) - c ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2))) ∧
    (FFdual = (4 / c) * (E 0 * B 0 + E 1 * B 1 + E 2 * B 2)) ∧
    ((F * F).re = ((c ^ 2 / 2 : ℝ) : ℂ) * ((FF : ℂ) - Complex.I * (FFdual : ℂ))) := by
  intro F_cov F_con F_dual FF FFdual F
  have hFF : FF = -(2 / c ^ 2) * ((E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) -
      c ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2)) := by
    simp only [FF, F_cov, F_con, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hc]; ring
  have hFFd : FFdual = (4 / c) * (E 0 * B 0 + E 1 * B 1 + E 2 * B 2) := by
    simp only [FFdual, F_cov, F_dual, Fin.sum_univ_four]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hc]; ring
  refine ⟨?_, hFF, hFFd, ?_⟩
  · ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [F_cov, neg_div]
  · apply Complex.ext
    · have hre : ((F * F).re).re =
          -((E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) - c ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2)) := by
        simp [F, maxwellBiquat, bivec]; ring
      rw [hre]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, one_mul, zero_sub, hFF]
      field_simp [hc]
    · have him : ((F * F).re).im = -(2 * c * (E 0 * B 0 + E 1 * B 1 + E 2 * B 2)) := by
        simp [F, maxwellBiquat, bivec]; ring
      rw [him]
      simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, one_mul, add_zero, zero_sub, hFFd]
      field_simp [hc]; ring

/-- **Biquaternionic Hermitian Energy-Poynting Identity**:
For `F = (E + i_c c B) · e` with `ε₀ μ₀ c² = 1`:
- Scalar part of `(ε₀ / 2) (F * hConj F)` is purely real and equals the exact EM energy density
  `u_EM = (1/2) (ε₀ |E|² + (1/μ₀) |B|²)`;
- Vector parts of `(ε₀ / 2) (F * hConj F)` are purely imaginary (`i_c`) and equal `(1/c) S_Poynting`,
  where `S_Poynting = (1/μ₀) (E × B)`! -/
theorem maxwell_biquat_energy_poynting {ε₀ μ₀ c : ℝ} (hμ : μ₀ ≠ 0) (hc : c ≠ 0)
    (hspeed : ε₀ * μ₀ * c ^ 2 = 1) (E B : Fin 3 → ℝ) :
    let F := maxwellBiquat c E B
    let P := F * hConj F
    let uEM := (1 / 2 : ℝ) * (ε₀ * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) +
                              (1 / μ₀) * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2))
    let S0 := (1 / μ₀) * (E 1 * B 2 - E 2 * B 1)
    let S1 := (1 / μ₀) * (E 2 * B 0 - E 0 * B 2)
    let S2 := (1 / μ₀) * (E 0 * B 1 - E 1 * B 0)
    ((ε₀ / 2) * P.re.re = uEM ∧ P.re.im = 0) ∧
    (P.imI.re = 0 ∧ (ε₀ / 2) * P.imI.im = S0 / c) ∧
    (P.imJ.re = 0 ∧ (ε₀ / 2) * P.imJ.im = S1 / c) ∧
    (P.imK.re = 0 ∧ (ε₀ / 2) * P.imK.im = S2 / c) := by
  intro F P uEM S0 S1 S2
  have hεc2 : ε₀ * c ^ 2 = 1 / μ₀ := by field_simp [hμ]; linarith
  have hεc : ε₀ * c = 1 / (μ₀ * c) := by field_simp [hμ, hc]; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hre : P.re.re = (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) + c ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
      simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
    rw [hre]
    calc (ε₀ / 2) * ((E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) + c ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2))
        = (1 / 2 : ℝ) * (ε₀ * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) +
            (ε₀ * c ^ 2) * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2)) := by ring
      _ = uEM := by rw [hεc2]
  · simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
  · simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
  · have hI : P.imI.im = 2 * c * (E 1 * B 2 - E 2 * B 1) := by
      simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
    rw [hI]
    calc (ε₀ / 2) * (2 * c * (E 1 * B 2 - E 2 * B 1))
        = (ε₀ * c) * (E 1 * B 2 - E 2 * B 1) := by ring
      _ = (1 / (μ₀ * c)) * (E 1 * B 2 - E 2 * B 1) := by rw [hεc]
      _ = S0 / c := by simp only [S0]; field_simp [hμ, hc]
  · simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
  · have hJ : P.imJ.im = 2 * c * (E 2 * B 0 - E 0 * B 2) := by
      simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
    rw [hJ]
    calc (ε₀ / 2) * (2 * c * (E 2 * B 0 - E 0 * B 2))
        = (ε₀ * c) * (E 2 * B 0 - E 0 * B 2) := by ring
      _ = (1 / (μ₀ * c)) * (E 2 * B 0 - E 0 * B 2) := by rw [hεc]
      _ = S1 / c := by simp only [S1]; field_simp [hμ, hc]
  · simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
  · have hK : P.imK.im = 2 * c * (E 0 * B 1 - E 1 * B 0) := by
      simp [P, F, maxwellBiquat, bivec, hConj, qConj, cConj]; ring
    rw [hK]
    calc (ε₀ / 2) * (2 * c * (E 0 * B 1 - E 1 * B 0))
        = (ε₀ * c) * (E 0 * B 1 - E 1 * B 0) := by ring
      _ = (1 / (μ₀ * c)) * (E 0 * B 1 - E 1 * B 0) := by rw [hεc]
      _ = S2 / c := by simp only [S2]; field_simp [hμ, hc]

/-- **Exact `SL(2, ℂ)` Lorentz Invariance of the Biquaternionic Maxwell Field**:
For ANY unit biquaternion `L ∈ SL(2, ℂ)` (`L * qConj L = 1`, which implies `qConj L * L = 1`)
and ANY pure-vector biquaternion `F` (`F.re = 0`), the Lorentz-transformed field
`F' = L * F * qConj L` satisfies:
1. `F'` remains pure-vector (`F'.re = 0`),
2. `F' * qConj F' = F * qConj F` and `F' * F' = F * F` identically!
Hence BOTH `|E|² - c²|B|²` and `2 c (E·B)` are exact `SL(2, ℂ)` Lorentz invariants. -/
theorem biquat_sl2c_lorentz_invariance (L F : Biquat)
    (hL : L * qConj L = 1) (hF : F.re = 0) :
    let F' := L * F * qConj L
    (qConj L * L = 1) ∧
    (F'.re = 0) ∧
    (F' * F' = F * F) ∧
    (F' * qConj F' = F * qConj F) := by
  intro F'
  have hnorm : L.re ^ 2 + L.imI ^ 2 + L.imJ ^ 2 + L.imK ^ 2 = 1 := by
    have h0 := congr_arg QuaternionAlgebra.re hL
    simp [qConj] at h0
    linear_combination h0
  have hLqL : qConj L * L = 1 := by
    ext <;> simp [qConj]
    · linear_combination hnorm
    · ring
    · ring
    · ring
  have hF_qConj : qConj F = -F := by
    ext <;> simp [qConj, hF]
  have hF're : F'.re = 0 := by
    simp [F', qConj, hF]; ring
  have hF2_scalar : ∃ s : ℂ, F * F = ⟨s, 0, 0, 0⟩ := by
    refine ⟨-(F.imI ^ 2 + F.imJ ^ 2 + F.imK ^ 2), ?_⟩
    ext <;> simp [hF] <;> ring
  have hF2_comm : L * (F * F) = (F * F) * L := by
    rcases hF2_scalar with ⟨s, hs⟩
    rw [hs]
    ext <;> simp <;> ring
  have hF'2 : F' * F' = F * F := by
    calc F' * F' = (L * F * qConj L) * (L * F * qConj L) := rfl
      _ = L * F * (qConj L * L) * F * qConj L := by simp [mul_assoc]
      _ = L * (F * F) * qConj L := by rw [hLqL, mul_one]; simp [mul_assoc]
      _ = (F * F) * (L * qConj L) := by rw [hF2_comm, mul_assoc]
      _ = F * F := by rw [hL, mul_one]
  have hF'_qConj : qConj F' = -F' := by
    ext <;> simp [qConj, hF're]
  refine ⟨hLqL, hF're, hF'2, ?_⟩
  rw [hF'_qConj, hF_qConj, mul_neg, mul_neg, hF'2]

/-- Explicit `SL(2, ℂ)` generators: spatial rotation by angle `θ` around unit axis `n` and
Lorentz boost by rapidity `η` along unit axis `n` both satisfy `L * qConj L = 1`. -/
theorem sl2c_rotation_and_boost_unit (θ η : ℝ) (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    let Lrot : Biquat :=
      ⟨(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) * n 0 : ℂ),
       (Real.sin (θ / 2) * n 1 : ℂ), (Real.sin (θ / 2) * n 2 : ℂ)⟩
    let Lboost : Biquat :=
      ⟨(Real.cosh (η / 2) : ℂ), Complex.I * (Real.sinh (η / 2) * n 0 : ℂ),
       Complex.I * (Real.sinh (η / 2) * n 1 : ℂ), Complex.I * (Real.sinh (η / 2) * n 2 : ℂ)⟩
    (Lrot * qConj Lrot = 1) ∧ (Lboost * qConj Lboost = 1) := by
  intro Lrot Lboost
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hch : Real.cosh (η / 2) ^ 2 - Real.sinh (η / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (η / 2)
  set ct : ℝ := Real.cos (θ / 2)
  set st : ℝ := Real.sin (θ / 2)
  set ch : ℝ := Real.cosh (η / 2)
  set sh : ℝ := Real.sinh (η / 2)
  have hLrot : Lrot = ⟨(ct : ℂ), (st * n 0 : ℂ), (st * n 1 : ℂ), (st * n 2 : ℂ)⟩ := rfl
  have hLboost : Lboost =
      ⟨(ch : ℂ), Complex.I * (sh * n 0 : ℂ), Complex.I * (sh * n 1 : ℂ),
       Complex.I * (sh * n 2 : ℂ)⟩ := rfl
  rw [hLrot, hLboost]
  refine ⟨?_, ?_⟩
  · ext
    · apply Complex.ext
      · simp [qConj]; nlinarith [hn, hcs]
      · simp [qConj]
    · simp [qConj]; ring
    · simp [qConj]; ring
    · simp [qConj]; ring
  · ext
    · apply Complex.ext
      · simp [qConj]; nlinarith [hn, hch]
      · simp [qConj]
    · simp [qConj]; ring
    · simp [qConj]; ring
    · simp [qConj]; ring

/-- **4D Electromagnetic Stress-Energy Tensor**:
In signature `(-, +, +, +)` and SI units (`ε₀ μ₀ c² = 1`):
- `T 0 0 = u_EM = (1/2)(ε₀ |E|² + (1/μ₀) |B|²)`,
- `T 0 j = T j 0 = -S_j / c` (energy flux / momentum density),
- `T i j = σ_{ij} = u_EM δ_{ij} - ε₀ E_i E_j - (1/μ₀) B_i B_j` (Maxwell stress tensor). -/
noncomputable def emStressEnergy (ε₀ μ₀ c : ℝ) (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := (1 / 2 : ℝ) * (ε₀ * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) +
                          (1 / μ₀) * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2))
  let S : Fin 3 → ℝ := ![ (1 / μ₀) * (E 1 * B 2 - E 2 * B 1),
                          (1 / μ₀) * (E 2 * B 0 - E 0 * B 2),
                          (1 / μ₀) * (E 0 * B 1 - E 1 * B 0) ]
  Matrix.of fun μ ν =>
    match μ, ν with
    | 0, 0 => u
    | 0, ⟨j + 1, hj⟩ => -S ⟨j, Nat.lt_of_succ_lt_succ hj⟩ / c
    | ⟨i + 1, hi⟩, 0 => -S ⟨i, Nat.lt_of_succ_lt_succ hi⟩ / c
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        let ii : Fin 3 := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        let jj : Fin 3 := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (if ii = jj then u else 0) - ε₀ * E ii * E jj - (1 / μ₀) * B ii * B jj

/-- **Symmetry and Exact 4D Tracelessness of `T^{EM}_{μν}`**:
1. `(emStressEnergy ε₀ μ₀ c E B)ᵀ = emStressEnergy ε₀ μ₀ c E B`;
2. `-T₀₀ + T₁₁ + T₂₂ + T₃₃ = 0` identically (so 4D EM decouples from conformal scalar gravity!). -/
theorem emStressEnergy_symm_and_traceless (ε₀ μ₀ c : ℝ) (E B : Fin 3 → ℝ) :
    let T := emStressEnergy ε₀ μ₀ c E B
    (T.transpose = T) ∧
    (-T 0 0 + T 1 1 + T 2 2 + T 3 3 = 0) := by
  intro T
  refine ⟨?_, ?_⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [T, emStressEnergy, Matrix.transpose_apply] <;> ring
  · simp [T, emStressEnergy]
    ring

/-- **Exact Poynting Energy Balance from Maxwell's Equations**:
From Faraday `∂_t B = -∇ × E` and Ampère--Maxwell `∇ × B = μ₀ J + (1/c²) ∂_t E`
(with `ε₀ μ₀ c² = 1`) and the vector identity `∇·(E × B) = B·(∇ × E) - E·(∇ × B)`,
the electromagnetic energy density `u_EM` and Poynting vector `S = (1/μ₀)(E × B)` obey
`∂_t u_EM + ∇ · S = -(J · E)`. -/
theorem poynting_energy_balance
    {ε₀ μ₀ c : ℝ} (hμ : μ₀ ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (E B J dtE dtB curlE curlB : Fin 3 → ℝ)
    (hFaraday : ∀ k, dtB k = -curlE k)
    (hAmpere : ∀ k, curlB k = μ₀ * J k + dtE k / c ^ 2) :
    let dt_u := ∑ k : Fin 3, (ε₀ * E k * dtE k + (1 / μ₀) * B k * dtB k)
    let div_S := (1 / μ₀) * ∑ k : Fin 3, (B k * curlE k - E k * curlB k)
    let JdotE := ∑ k : Fin 3, J k * E k
    dt_u + div_S = -JdotE := by
  intro dt_u div_S JdotE
  have hc : c ≠ 0 := by
    intro h; rw [h] at hspeed; norm_num at hspeed
  have hεc : 1 / (μ₀ * c ^ 2) = ε₀ := by
    field_simp [hμ, hc]; linarith
  simp only [dt_u, div_S, JdotE, Fin.sum_univ_three, hFaraday, hAmpere]
  have hterm : ∀ k : Fin 3,
      ε₀ * E k * dtE k + 1 / μ₀ * B k * -curlE k +
        1 / μ₀ * (B k * curlE k - E k * (μ₀ * J k + dtE k / c ^ 2)) =
      -(J k * E k) := by
    intro k
    have h1 : 1 / μ₀ * (E k * (dtE k / c ^ 2)) = ε₀ * E k * dtE k := by
      calc 1 / μ₀ * (E k * (dtE k / c ^ 2))
          = (1 / (μ₀ * c ^ 2)) * E k * dtE k := by ring
        _ = ε₀ * E k * dtE k := by rw [hεc]
    have h2 : 1 / μ₀ * (E k * (μ₀ * J k)) = J k * E k := by
      field_simp [hμ]
    linarith [h1, h2]
  linarith [hterm 0, hterm 1, hterm 2]

/-- **Exact Lorentz-Force / Electromagnetic Momentum Balance (x-component, by symmetry all components)**:
From Gauss's laws `∇·E = ρ/ε₀`, `∇·B = 0`, Faraday `∂_t B = -∇×E`, and Ampère--Maxwell
`∇×B - (1/c²) ∂_t E = μ₀ J` (with `ε₀ μ₀ c² = 1`), the momentum density `g = ε₀ (E × B)` and
Maxwell stress divergence `∂_j σ_{xj}` obey `∂_t g_x + ∂_j σ_{xj} = -(ρ E_x + (J × B)_x)`. -/
theorem lorentz_force_momentum_balance_x
    {ε₀ μ₀ c ρ : ℝ} (hε : ε₀ ≠ 0) (hμ : μ₀ ≠ 0) (hspeed : ε₀ * μ₀ * c ^ 2 = 1)
    (E B J : Fin 3 → ℝ)
    (dE dB : Fin 3 → Fin 3 → ℝ) -- dE j k = ∂_j E_k, dB j k = ∂_j B_k
    (dtE dtB : Fin 3 → ℝ)
    (hGaussE : dE 0 0 + dE 1 1 + dE 2 2 = ρ / ε₀)
    (hGaussB : dB 0 0 + dB 1 1 + dB 2 2 = 0)
    (hFar1 : dtB 1 = -(dE 2 0 - dE 0 2))
    (hFar2 : dtB 2 = -(dE 0 1 - dE 1 0))
    (hAmp1 : dB 2 0 - dB 0 2 = μ₀ * J 1 + dtE 1 / c ^ 2)
    (hAmp2 : dB 0 1 - dB 1 0 = μ₀ * J 2 + dtE 2 / c ^ 2) :
    let dt_gx := ε₀ * (dtE 1 * B 2 + E 1 * dtB 2 - dtE 2 * B 1 - E 2 * dtB 1)
    -- ∂_j σ_{xj} = ∂_x u - ε₀ (∂_j E_j E_x + E_j ∂_j E_x) - (1/μ₀) (∂_j B_j B_x + B_j ∂_j B_x)
    let dx_u := ε₀ * (E 0 * dE 0 0 + E 1 * dE 0 1 + E 2 * dE 0 2) +
                (1 / μ₀) * (B 0 * dB 0 0 + B 1 * dB 0 1 + B 2 * dB 0 2)
    let div_sigma_x := dx_u
      - ε₀ * ((dE 0 0 + dE 1 1 + dE 2 2) * E 0 + (E 0 * dE 0 0 + E 1 * dE 1 0 + E 2 * dE 2 0))
      - (1 / μ₀) * ((dB 0 0 + dB 1 1 + dB 2 2) * B 0 + (B 0 * dB 0 0 + B 1 * dB 1 0 + B 2 * dB 2 0))
    dt_gx + div_sigma_x = -(ρ * E 0 + (J 1 * B 2 - J 2 * B 1)) := by
  intro dt_gx dx_u div_sigma_x
  have hc : c ≠ 0 := by
    intro h; rw [h] at hspeed; norm_num at hspeed
  have hdtE1 : ε₀ * dtE 1 = (1 / μ₀) * (dB 2 0 - dB 0 2) - J 1 := by
    have h1 : dtE 1 = c ^ 2 * (dB 2 0 - dB 0 2 - μ₀ * J 1) := by
      field_simp [hc] at hAmp1; linarith
    rw [h1]
    have hεc2 : ε₀ * c ^ 2 = 1 / μ₀ := by field_simp [hμ]; linarith
    calc ε₀ * (c ^ 2 * (dB 2 0 - dB 0 2 - μ₀ * J 1))
        = (ε₀ * c ^ 2) * (dB 2 0 - dB 0 2 - μ₀ * J 1) := by ring
      _ = (1 / μ₀) * (dB 2 0 - dB 0 2 - μ₀ * J 1) := by rw [hεc2]
      _ = (1 / μ₀) * (dB 2 0 - dB 0 2) - J 1 := by field_simp [hμ]
  have hdtE2 : ε₀ * dtE 2 = (1 / μ₀) * (dB 0 1 - dB 1 0) - J 2 := by
    have h2 : dtE 2 = c ^ 2 * (dB 0 1 - dB 1 0 - μ₀ * J 2) := by
      field_simp [hc] at hAmp2; linarith
    rw [h2]
    have hεc2 : ε₀ * c ^ 2 = 1 / μ₀ := by field_simp [hμ]; linarith
    calc ε₀ * (c ^ 2 * (dB 0 1 - dB 1 0 - μ₀ * J 2))
        = (ε₀ * c ^ 2) * (dB 0 1 - dB 1 0 - μ₀ * J 2) := by ring
      _ = (1 / μ₀) * (dB 0 1 - dB 1 0 - μ₀ * J 2) := by rw [hεc2]
      _ = (1 / μ₀) * (dB 0 1 - dB 1 0) - J 2 := by field_simp [hμ]
  have hρ : ε₀ * (ρ / ε₀) = ρ := by field_simp [hε]
  dsimp only [dt_gx, div_sigma_x, dx_u]
  rw [hGaussE, hGaussB, hFar1, hFar2]
  have hterm1 : ε₀ * (dtE 1 * B 2) = (ε₀ * dtE 1) * B 2 := by ring
  have hterm2 : ε₀ * (dtE 2 * B 1) = (ε₀ * dtE 2) * B 1 := by ring
  have hterm3 : ε₀ * (ρ / ε₀ * E 0) = ρ * E 0 := by
    calc ε₀ * (ρ / ε₀ * E 0) = (ε₀ * (ρ / ε₀)) * E 0 := by ring
      _ = ρ * E 0 := by rw [hρ]
  linear_combination B 2 * hdtE1 - B 1 * hdtE2 - E 0 * hρ

/-! ### Part 3: Local Rindler-Unruh-Clausius Horizon Thermodynamics & Null-Cone Uniqueness -/

/-- **Local Rindler-Unruh-Clausius `ℏ`-Cancellation & Einstein Coupling Recovery (Jacobson 1995)**:
With Unruh temperature `T_U = ℏ a / (2π c k_B)`, Planck area `ℓ_P² = ℏ G / c³`,
Bekenstein--Hawking horizon entropy shift `δS_H = k_B δA / (4 ℓ_P²)`,
horizon heat flux `δQ = (a / c²) I_T`, and Raychaudhuri area focusing `δA = I_R`:
1. `T_U * δS_H = (a c² / (8π G)) I_R` — BOTH `ℏ` and `k_B` cancel identically!
2. The Clausius relation `δQ = T_U δS_H` cancels proper acceleration `a` identically and is
   equivalent to `I_R = (8π G / c⁴) I_T`! -/
theorem rindler_unruh_clausius_einstein_coupling
    {ℏ a c kB G I_T I_R : ℝ}
    (hℏ : ℏ ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hkB : kB ≠ 0) (hG : G ≠ 0) :
    let T_U := ℏ * a / (2 * Real.pi * c * kB)
    let lP2 := ℏ * G / c ^ 3
    let δS_H := kB * I_R / (4 * lP2)
    let δQ := (a / c ^ 2) * I_T
    (T_U * δS_H = (a * c ^ 2 / (8 * Real.pi * G)) * I_R) ∧
    (δQ = T_U * δS_H ↔ I_R = (8 * Real.pi * G / c ^ 4) * I_T) := by
  intro T_U lP2 δS_H δQ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hprod : T_U * δS_H = (a * c ^ 2 / (8 * Real.pi * G)) * I_R := by
    simp only [T_U, lP2, δS_H]
    field_simp [hℏ, ha, hc, hkB, hG, hpi]
    ring
  refine ⟨hprod, ?_⟩
  rw [hprod]
  constructor
  · intro h
    have hmul := congr_arg (· * (8 * Real.pi * G / (a * c ^ 2))) h
    dsimp only [δQ] at hmul
    have hlhs : a / c ^ 2 * I_T * (8 * Real.pi * G / (a * c ^ 2)) =
        8 * Real.pi * G / c ^ 4 * I_T := by
      field_simp [ha, hc, hG, hpi]
    have hrhs : a * c ^ 2 / (8 * Real.pi * G) * I_R * (8 * Real.pi * G / (a * c ^ 2)) = I_R := by
      field_simp [ha, hc, hG, hpi]
    linarith
  · intro h
    rw [h]
    dsimp only [δQ]
    field_simp [ha, hc, hG, hpi]

/-- 4D Minkowski metric `η = diag(-1, 1, 1, 1)` in signature `(-, +, +, +)`. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- **4D Null-Cone Symmetric Tensor Uniqueness (Algebraic Core of Jacobson's Theorem)**:
If a symmetric `4×4` real matrix `S` (`Sᵀ = S`) satisfies `kᵀ S k = 0` for every Minkowski null
vector `k ∈ ℝ⁴` (`-k₀² + k₁² + k₂² + k₃² = 0`), then `S = (-S 0 0) • η` identically! -/
theorem null_cone_symmetric_tensor_uniqueness
    (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hSym : S.transpose = S)
    (hNull : ∀ k : Fin 4 → ℝ, -(k 0) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 →
      (∑ μ : Fin 4, ∑ ν : Fin 4, S μ ν * k μ * k ν) = 0) :
    ∃ f : ℝ, S = f • minkowskiEta := by
  have hS : ∀ μ ν : Fin 4, S ν μ = S μ ν := fun μ ν => congr_fun (congr_fun hSym μ) ν
  -- Null basis tests: `(1, ±1, 0, 0)`, `(1, 0, ±1, 0)`, `(1, 0, 0, ±1)`
  have h1p := hNull ![1, 1, 0, 0] (by norm_num)
  have h1m := hNull ![1, -1, 0, 0] (by norm_num)
  have h2p := hNull ![1, 0, 1, 0] (by norm_num)
  have h2m := hNull ![1, 0, -1, 0] (by norm_num)
  have h3p := hNull ![1, 0, 0, 1] (by norm_num)
  have h3m := hNull ![1, 0, 0, -1] (by norm_num)
  -- Rational Pythagorean null tests: `(5, 3, 4, 0)`, `(5, 3, 0, 4)`, `(5, 0, 3, 4)`
  have h12 := hNull ![5, 3, 4, 0] (by norm_num)
  have h13 := hNull ![5, 3, 0, 4] (by norm_num)
  have h23 := hNull ![5, 0, 3, 4] (by norm_num)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1p h1m h2p h2m h3p h3m h12 h13 h23
  have hs01 := hS 0 1; have hs02 := hS 0 2; have hs03 := hS 0 3
  have hs12 := hS 1 2; have hs13 := hS 1 3; have hs23 := hS 2 3
  have e01 : S 0 1 = 0 := by linarith
  have e11 : S 1 1 = -S 0 0 := by linarith
  have e02 : S 0 2 = 0 := by linarith
  have e22 : S 2 2 = -S 0 0 := by linarith
  have e03 : S 0 3 = 0 := by linarith
  have e33 : S 3 3 = -S 0 0 := by linarith
  have e12 : S 1 2 = 0 := by linarith
  have e13 : S 1 3 = 0 := by linarith
  have e23 : S 2 3 = 0 := by linarith
  refine ⟨-S 0 0, ?_⟩
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiEta, Matrix.smul_apply] <;> linarith

/-- **Smooth Contracted-Bianchi Identification of the Global Cosmological Constant `Λ`
(`thm:bandwidth_einstein`)**:
Along any smooth connected 1-parameter spacetime path `t ↦ x(t)` with differentiable Ricci scalar
`R_scalar(t)` and null-cone multiplier `f(t)` (`HasDerivAt R_scalar (dR t) t`, `HasDerivAt f (df t) t`),
the contracted Riemannian Bianchi identity (`divR(t) = (1/2) dR(t)`), local stress-energy
conservation (`divT(t) = 0`), and divergence of `R_{μν} + f g_{μν} = κ T_{μν}` (`divR + df = κ divT`)
imply `(d/dt)(f(t) + (1/2) R_scalar(t)) = 0` everywhere, which by Mathlib's
`is_const_of_deriv_eq_zero` forces a **single global integration constant `Λ : ℝ`** such that
`∀ t : ℝ, f t = -(1 / 2) R_scalar t + Λ` (uniquely recovering `G_{μν} + Λ g_{μν} = κ T_{μν}`)! -/
theorem bianchi_fixes_cosmological_constant
    {R_scalar f divR dR df divT : ℝ → ℝ} {κ : ℝ}
    (hR : ∀ t, HasDerivAt R_scalar (dR t) t)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hBianchi : ∀ t, divR t = (1 / 2 : ℝ) * dR t)
    (hCons : ∀ t, divT t = 0)
    (hDivEq : ∀ t, divR t + df t = κ * divT t) :
    (∀ t, df t + (1 / 2 : ℝ) * dR t = 0) ∧
    (∃ Λ : ℝ, ∀ t : ℝ, f t = -(1 / 2 : ℝ) * R_scalar t + Λ) := by
  have hzero : ∀ t, df t + (1 / 2 : ℝ) * dR t = 0 := by
    intro t
    have h1 := hDivEq t
    rw [hBianchi t, hCons t, mul_zero] at h1
    linarith
  refine ⟨hzero, ?_⟩
  let g : ℝ → ℝ := fun t => f t + (1 / 2 : ℝ) * R_scalar t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hsum := (hf t).add ((hR t).const_mul (1 / 2 : ℝ))
    rw [hzero t] at hsum
    exact hsum
  have hdiff : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hderiv : ∀ t, deriv g t = 0 := fun t => (hg t).deriv
  refine ⟨g 0, fun t => ?_⟩
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hdiff hderiv t 0
  simp only [g] at hconst ⊢
  linarith

/-! ### Part 4: Sakharov / Seeley--DeWitt Heat-Kernel UV Scaling & Dimensional Audit -/

/-- Dimensional exponent vector of wavenumber cutoff `Λ_UV` (`L⁻¹`): `M^0 L^{-1} T^0`. -/
def dimInvLength : DimVec := ![0, -1, 0]

/-- **Sakharov Induced-Gravity Dimensional Identity**:
In 4D, the Seeley--DeWitt `a_2` heat-kernel scaling `G_ind⁻¹ = κ₂ ℏ Λ_UV² / c³` has exact
mechanical dimensions `M L^{-3} T^2 = [G⁻¹]`, and the `a_0` vacuum-energy scaling
`ρ_vac = κ₀ ℏ c Λ_UV⁴` has exact energy-density dimensions `M L^{-1} T^{-2}`. -/
theorem sakharov_heat_kernel_dimensions :
    ((1 : ℚ) • dimHbar + (2 : ℚ) • dimInvLength + (-3 : ℚ) • dimC = (-1 : ℚ) • dimG) ∧
    ((1 : ℚ) • dimHbar + (1 : ℚ) • dimC + (4 : ℚ) • dimInvLength = ![1, -1, -2]) := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
      (simp only [dimHbar, dimInvLength, dimC, dimG, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
       norm_num)
  · ext i
    fin_cases i <;>
      (simp only [dimHbar, dimInvLength, dimC, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
       norm_num)

/-- **Sakharov `ℏ` / UV-Cutoff Audit**:
For `G_ind = c³ / (κ₂ ℏ Λ_UV²)` and vacuum energy `ρ_vac = κ₀ ℏ c Λ_UV⁴`:
1. The induced Planck area `ℓ_P² = ℏ G_ind / c³ = 1 / (κ₂ Λ_UV²)` is independent of `ℏ`,
   while `G_ind` itself scales inversely with `ℏ` (reconciling with `SGM.Basic.no_grav_action_constant`);
2. The induced Einstein cosmological constant `Λ_ind = (8π G_ind / c⁴) ρ_vac = (8π κ₀ / κ₂) Λ_UV²`
   also cancels `ℏ` and `c`, scaling quadratically with the UV cutoff `Λ_UV²`. -/
theorem sakharov_hbar_and_hierarchy_audit
    {ℏ c Λ_UV κ₀ κ₂ : ℝ} (hℏ : ℏ ≠ 0) (hc : c ≠ 0) (hΛ : Λ_UV ≠ 0) (hκ₂ : κ₂ ≠ 0) :
    let G_ind := c ^ 3 / (κ₂ * ℏ * Λ_UV ^ 2)
    let lP2 := ℏ * G_ind / c ^ 3
    let ρ_vac := κ₀ * ℏ * c * Λ_UV ^ 4
    let Λ_ind := (8 * Real.pi * G_ind / c ^ 4) * ρ_vac
    (lP2 = 1 / (κ₂ * Λ_UV ^ 2)) ∧
    (Λ_ind = (8 * Real.pi * κ₀ / κ₂) * Λ_UV ^ 2) := by
  intro G_ind lP2 ρ_vac Λ_ind
  refine ⟨?_, ?_⟩
  · simp only [lP2, G_ind]
    field_simp [hℏ, hc, hΛ, hκ₂]
  · simp only [Λ_ind, G_ind, ρ_vac]
    field_simp [hℏ, hc, hΛ, hκ₂]

end SGM.Fields

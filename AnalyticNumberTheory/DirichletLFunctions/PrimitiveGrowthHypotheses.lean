import AnalyticNumberTheory.DirichletLFunctions.NearOneEulerFactors

/-! # Uniform growth in variable strips at primitive conductors -/

noncomputable section

open Complex Real Filter
namespace AnalyticNumberTheory.DirichletLFunctions

/-- A positive growth exponent and strip width for primitive L-functions.
The exponent increases and the width decreases in the conductor and height.
Only heights of absolute value at least two enter the growth hypothesis. -/
structure PrimitiveStripGrowth (φ θ : ℕ → ℝ → ℝ) : Prop where
  /-- The growth exponent is positive on the conductor-height domain. -/
  exponent_pos : ∀ {q : ℕ} {t : ℝ}, 0<q → 0≤t → 0<φ q t
  /-- Every strip has positive width. -/
  width_pos : ∀ {q : ℕ} {t : ℝ}, 0<q → 0≤t → 0<θ q t
  /-- The assumed strip has width at most one. -/
  width_le_one : ∀ {q : ℕ} {t : ℝ}, 0<q → 0≤t → θ q t≤1
  /-- Increasing the modulus or height may increase the allowed growth. -/
  exponent_mono : ∀ {d q : ℕ} {u v : ℝ}, 0<d → d≤q → 0≤u → u≤v → φ d u≤φ q v
  /-- Increasing the modulus or height may decrease the available width. -/
  width_anti : ∀ {d q : ℕ} {u v : ℝ}, 0<d → d≤q → 0≤u → u≤v → θ q v≤θ d u
  /-- The growth exponent tends to infinity with height already at modulus one. -/
  exponent_tendsto : Tendsto (φ 1) atTop atTop
  /-- The reciprocal strip width costs at most an absolute multiple of the exponential growth bound. -/
  inv_width_bound : ∃ K : ℝ, 1≤K ∧ ∀ {q : ℕ} {t : ℝ}, 0<q → 0≤t → (θ q t)⁻¹ ≤ K*Real.exp (φ q t)
  /-- One implied constant bounds the primitive L-functions on their strips above height two. -/
  primitive_bound : ∃ G : ℝ, 1≤G ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ z : ℂ, 2≤|z.im| → 1-θ q |z.im|≤z.re → z.re≤2 →
      ‖χ.LFunction z‖ ≤ G*Real.exp (φ q |z.im|)

/-- The denominator of the region obtained from general primitive strip growth. -/
def stripGrowthDenom (φ θ : ℕ → ℝ → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  φ q (2*t+1)/θ q (2*t+1)+Real.log (2*(q:ℝ))

/-- Both terms in the denominator are positive; the logarithmic term alone
suffices to compare the bounded-height region with the classical one. -/
theorem log_two_level_le_stripGrowthDenom {φ θ : ℕ → ℝ → ℝ} (H : PrimitiveStripGrowth φ θ)
    {q : ℕ} (hq : 0<q) {t : ℝ} (ht : 0≤t) : Real.log (2*(q:ℝ)) ≤ stripGrowthDenom φ θ q t :=
  le_add_of_nonneg_left (div_nonneg (H.exponent_pos hq (by linarith)).le (H.width_pos hq (by linarith)).le)

/-- A bound on primitive L-functions gives the corresponding strip estimate
for every inducing level, with all additional dependence on q explicit. -/
theorem LFunction_bound_of_primitive_strip_growth {φ θ : ℕ → ℝ → ℝ} (H : PrimitiveStripGrowth φ θ) :
    ∃ G : ℝ, 1≤G ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) {u r : ℝ},
      2≤|z.im| → |z.im|≤u → 0≤r → r≤θ q u → 1-r≤z.re → z.re≤2 →
        ‖χ.LFunction z‖ ≤ (G*Real.exp (φ q u))*((q:ℝ)^r*(1+Real.log q)) := by
  obtain ⟨G,hG,hp⟩ := H.primitive_bound
  refine ⟨G,hG,?_⟩
  intro q _ χ z u r ht hu hr hw hs hs'
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := NeZero.pos χ.conductor
  have hdq := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hθ := H.width_anti hd hdq (abs_nonneg z.im) hu
  have hφ := H.exponent_mono hd hdq (abs_nonneg z.im) hu
  have hp' := hp χ.primitiveCharacter χ.primitiveCharacter_isPrimitive z ht (by linarith only [hs,hw,hθ]) hs'
  have hz : z≠1 := by intro he; rw [he,Complex.one_im,abs_zero] at ht; linarith
  have hch := norm_LFunction_changeLevel_near_one χ.conductor_dvd_level χ.primitiveCharacter hr hs (Or.inr hz)
  rw [χ.changeLevel_primitiveCharacter] at hch
  exact hch.trans (mul_le_mul_of_nonneg_right (hp'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ)
    (zero_le_one.trans hG))) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (by linarith only [Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast NeZero.pos q)])))

end AnalyticNumberTheory.DirichletLFunctions

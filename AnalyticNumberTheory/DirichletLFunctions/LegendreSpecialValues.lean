import AnalyticNumberTheory.DirichletLFunctions.ParityLogValues
import AnalyticNumberTheory.ExponentialSums.QuadraticGaussValues
import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # Quadratic Dirichlet values at one

At an odd prime the exact phase of the Gauss sum removes the complex
factor from the log-sine and first-moment formulas.
-/

noncomputable section

open Finset Complex
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.ExponentialSums

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- The complex Legendre character on a natural input is the ordinary integer symbol. -/
theorem legendreCharacter_natCast (n : ℕ) :
    legendreCharacter p (n : ZMod p) = ((legendreSym p (n : ℤ) : ℤ) : ℂ) := by
  simp [legendreCharacter, legendreSym, MulChar.ringHomComp_apply]

/-- The parity of the Legendre character is the mod-four character of its prime. -/
theorem legendreCharacter_neg_one (hp : p ≠ 2) :
    legendreCharacter p (-1) = ((ZMod.χ₄ p : ℤ) : ℂ) := by
  change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = _
  rw [quadraticChar_neg_one (by simpa only [ZMod.ringChar_zmod_n] using hp), ZMod.card]

private theorem legendre_inverse : (legendreCharacter p)⁻¹ = legendreCharacter p := by
  rw [← star_char_eq_inv]
  exact (isReal_iff_star_eq _).mp (isReal_intCast_character _)

private theorem legendre_weighted_sum (F : ℕ → ℝ) :
    ∑ a : ZMod p, legendreCharacter p a * (F a.val : ℂ) =
      ((∑ n ∈ range p, (legendreSym p (n : ℤ) : ℝ) * F n : ℝ) : ℂ) := by
  rw [sum_residues_eq_range, ofReal_sum]
  apply sum_congr rfl
  intro n hn
  simp only [legendreCharacter_natCast, ZMod.val_natCast_of_lt (mem_range.mp hn),
    ofReal_mul, ofReal_intCast]

/-- At a prime 1 modulo 4 the Legendre value is a real log-sine sum
with coefficient -1/√p. -/
theorem legendre_LFunction_one_of_one_mod_four (hp : p % 4 = 1) :
    (legendreCharacter p).LFunction 1 =
      ((-(∑ n ∈ range p, (legendreSym p (n : ℤ) : ℝ) *
        Real.log (2 * Real.sin (Real.pi * n / p))) / Real.sqrt p : ℝ) : ℂ) := by
  have h2 : p ≠ 2 := by omega
  have hχ := (legendreCharacter_real_primitive h2).2
  have hne := (isPrimitive_prime_iff_ne_one Fact.out _).mp hχ
  have he : (legendreCharacter p).Even := by
    change legendreCharacter p (-1) = 1
    rw [legendreCharacter_neg_one h2, ZMod.χ₄_nat_one_mod_four hp, Int.cast_one]
  rw [LFunction_one_even_eq_log_sine hχ hne he, legendre_inverse, legendreGaussSum_one_eq h2,
    ite_eq_left hp, one_mul]
  dsimp only [cyclotomicHalfAngle]
  rw [legendre_weighted_sum (fun n => Real.log (2 * Real.sin (Real.pi * n / p)))]
  push_cast
  rfl

/-- At a prime 3 modulo 4 the Legendre value is a rational multiple of π/√p,
determined by the signed sum of the least nonnegative representatives. -/
theorem legendre_LFunction_one_of_three_mod_four (hp : p % 4 = 3) :
    (legendreCharacter p).LFunction 1 =
      ((-Real.pi * (∑ n ∈ range p, (legendreSym p (n : ℤ) : ℝ) * n) /
        (p * Real.sqrt p) : ℝ) : ℂ) := by
  have h2 : p ≠ 2 := by omega
  have ho : (legendreCharacter p).Odd := by
    change legendreCharacter p (-1) = -1
    rw [legendreCharacter_neg_one h2, ZMod.χ₄_nat_three_mod_four hp, Int.cast_neg, Int.cast_one]
  rw [LFunction_one_odd_eq_first_moment (legendreCharacter_real_primitive h2).2 ho, legendre_inverse,
    legendreGaussSum_one_eq h2, ite_eq_right (by omega)]
  have hsum := legendre_weighted_sum (p := p) (fun n => (n : ℝ))
  simp only [ofReal_natCast] at hsum
  rw [hsum]
  push_cast
  field_simp [Complex.I_ne_zero]

/-- The quadratic character modulo three has L-value π/(3√3). -/
theorem legendre_LFunction_three_one :
    (legendreCharacter 3).LFunction 1 = ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
  rw [legendre_LFunction_one_of_three_mod_four (p := 3) (by decide)]
  norm_num [Finset.sum_range_succ]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The quadratic value modulo five in terms of the logarithm of the golden ratio. -/
theorem legendre_LFunction_five_one :
    (legendreCharacter 5).LFunction 1 =
      ((2 * Real.log ((1 + Real.sqrt 5) / 2) / Real.sqrt 5 : ℝ) : ℂ) := by
  let w (n : ℕ) := Real.log (2 * Real.sin (Real.pi * n / 5))
  let θ := Real.pi / 5
  have hp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [θ]; positivity) (by dsimp [θ]; linarith [Real.pi_pos])
  have hφ : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have h3 : w 3 = w 2 := by
    dsimp [w]
    rw [show Real.pi * 3 / 5 = Real.pi - Real.pi * 2 / 5 by ring, Real.sin_pi_sub]
  have h4 : w 4 = w 1 := by
    dsimp [w]
    rw [show Real.pi * 4 / 5 = Real.pi - Real.pi * 1 / 5 by ring, Real.sin_pi_sub]
    norm_num
  have hdiff : w 2 - w 1 = Real.log ((1 + Real.sqrt 5) / 2) := by
    have hs : 2 * Real.sin (Real.pi * 2 / 5) =
        (2 * Real.sin θ) * ((1 + Real.sqrt 5) / 2) := by
      rw [show Real.pi * 2 / 5 = 2 * θ by dsimp [θ]; ring, Real.sin_two_mul, show Real.cos θ = _ from Real.cos_pi_div_five]
      ring
    simp only [w, Nat.cast_ofNat, Nat.cast_one, mul_one, hs]
    rw [Real.log_mul (mul_pos (by norm_num) hp).ne' hφ.ne']
    dsimp only [θ]
    ring
  have hsum : (∑ n ∈ range 5, (legendreSym 5 (n : ℤ) : ℝ) * w n) = 2 * w 1 - 2 * w 2 := by
    norm_num [Finset.sum_range_succ, h3, h4]
    ring
  rw [legendre_LFunction_one_of_one_mod_four (p := 5) (by decide)]
  apply congrArg Complex.ofReal
  change -(∑ n ∈ range 5, (legendreSym 5 (n : ℤ) : ℝ) * w n) / _ = _
  rw [hsum, ← hdiff]
  ring

end AnalyticNumberTheory.DirichletLFunctions

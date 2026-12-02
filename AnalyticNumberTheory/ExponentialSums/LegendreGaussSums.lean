import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters
import AnalyticNumberTheory.DirichletLFunctions.GaussSums
import AnalyticNumberTheory.ExponentialSums.CompleteQuadraticSums

/-! # Legendre characters and quadratic phases

Counting square roots in the residue field identifies the quadratic
polynomial sum with the Gauss sum of the Legendre character. Completing
the square gives every linear twist as a multiple of one fixed Gauss sum.
-/

noncomputable section

open Finset
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.ExponentialSums

/-- Completing the square moves any linear term of the form 2ah into a
constant phase. This identity holds at even moduli and for nonunit a as well. -/
theorem completeQuadraticSum_complete_square {q : ℕ} [NeZero q] (a h : ZMod q) :
    completeQuadraticSum a (2 * a * h) =
      ZMod.stdAddChar (-(a * h ^ 2)) * completeQuadraticSum a 0 := by
  simp only [completeQuadraticSum, zero_mul, add_zero, mul_sum]
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (-(a * h ^ 2)) * ZMod.stdAddChar (a * (h + x) ^ 2) := by
      apply sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul]
      apply congrArg ZMod.stdAddChar
      ring
    _ = _ := Equiv.sum_comp (Equiv.addLeft h)
      (fun x : ZMod q => ZMod.stdAddChar (-(a * h ^ 2)) * ZMod.stdAddChar (a * x ^ 2))

variable {p : ℕ} [Fact p.Prime]

/-- The pushforward of counting measure under squaring modulo an odd prime
weights each residue y by 1 + (y/p). -/
theorem sum_over_squares_legendre (hp : p ≠ 2) (W : ZMod p → ℂ) :
    ∑ x : ZMod p, W (x ^ 2) = ∑ y : ZMod p, (1 + legendreCharacter p y) * W y := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hc (y : ZMod p) : ((univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℂ) =
      1 + legendreCharacter p y := by
    have eqs : {x : ZMod p | x ^ 2 = y}.toFinset = univ.filter (fun x : ZMod p => x ^ 2 = y) := by
      ext x
      simp
    have H := quadraticChar_card_sqrts hchar y
    rw [eqs, add_comm] at H
    change _ = 1 + ((quadraticChar (ZMod p) y : ℤ) : ℂ)
    exact_mod_cast H
  have hmap (x : ZMod p) (_ : x ∈ univ) : x ^ 2 ∈ univ := mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap (fun x => W (x ^ 2))]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ _x ∈ univ.filter (fun x : ZMod p => x ^ 2 = y), W y :=
      sum_congr rfl fun x hx => congrArg W (mem_filter.mp hx).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc]

/-- The untwisted quadratic sum equals the Legendre Gauss sum at nonzero
frequency. At frequency zero it contains the additional term p. -/
theorem completeQuadraticSum_eq_legendreGaussSum (hp : p ≠ 2) (a : ZMod p) :
    completeQuadraticSum a 0 = (if a = 0 then (p : ℂ) else 0) +
      DirichletLFunctions.gaussSum (legendreCharacter p) a := by
  simp only [completeQuadraticSum, zero_mul, add_zero]
  rw [sum_over_squares_legendre hp (fun y => ZMod.stdAddChar (a * y))]
  simp only [add_mul, one_mul, sum_add_distrib]
  congr 1
  simpa only [mul_comm a, ZMod.card, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)

/-- At an odd prime, the phase of every nondegenerate quadratic is the
completing-square phase times the Legendre symbol and the Gauss sum at one. -/
theorem completeQuadraticSum_prime_twist (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    let h := b / (2 * a)
    completeQuadraticSum a b = ZMod.stdAddChar (-(a * h ^ 2)) *
      (legendreCharacter p a * DirichletLFunctions.gaussSum (legendreCharacter p) 1) := by
  intro h
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by simpa only [ZMod.ringChar_zmod_n] using hp)
  have hh : 2 * a * h = b := by dsimp [h]; field_simp
  calc
    _ = completeQuadraticSum a (2 * a * h) := congrArg (completeQuadraticSum a) hh.symm
    _ = _ := by
      rw [completeQuadraticSum_complete_square, completeQuadraticSum_eq_legendreGaussSum hp,
        ite_eq_right ha, zero_add, gaussSum_eq_star_mul_of_isUnit _ ha.isUnit]
      simp [legendreCharacter, MulChar.ringHomComp_apply]

/-- The square of the Legendre Gauss sum is (-1)^(p/2) times p, with natural
division in the exponent. -/
theorem legendreGaussSum_one_sq (hp : p ≠ 2) :
    DirichletLFunctions.gaussSum (legendreCharacter p) 1 ^ 2 = (-1 : ℂ) ^ (p / 2) * p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hreal := legendreCharacter_real_primitive hp
  have hne := (isPrimitive_prime_iff_ne_one Fact.out _).mp hreal.2
  have hquad := MulChar.isQuadratic_iff_sq_eq_one.mpr ((isReal_iff_sq_eq_one _).mp hreal.1)
  rw [gaussSum_one_eq_mathlib, _root_.gaussSum_sq hne hquad (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * p = _
  rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp))]
  push_cast
  rfl

end AnalyticNumberTheory.ExponentialSums

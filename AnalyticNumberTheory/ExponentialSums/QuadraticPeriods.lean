import AnalyticNumberTheory.ExponentialSums.QuadraticGaussValues

/-! # Quadratic Gaussian periods

Split the nonzero residues of a prime field by their quadratic character.
Their additive character sums have sum −1 and difference equal to the
signed quadratic Gauss sum.
-/

noncomputable section

open Finset Complex
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.ExponentialSums

variable {p : ℕ} [Fact p.Prime]

/-- A fiber of the integer quadratic character in the prime residue field. -/
def legendreClass (p : ℕ) [Fact p.Prime] (ε : ℤ) : Finset (ZMod p) :=
  univ.filter fun a => quadraticChar (ZMod p) a = ε

/-- Partition any sum on the prime field into zero, squares and nonsquares. -/
theorem sum_eq_zero_add_legendreClasses {A : Type*} [AddCommMonoid A] (f : ZMod p → A) :
    ∑ x, f x = f 0 + (∑ x ∈ legendreClass p 1, f x) + ∑ x ∈ legendreClass p (-1), f x := by
  classical
  have hzero : f 0 = ∑ x : ZMod p, if x = 0 then f x else 0 := by simp
  rw [hzero, legendreClass, legendreClass, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h, hx]

/-- Multiplication by a unit permutes the two classes according to its own quadratic character. -/
theorem prod_mul_legendreClass {A : Type*} [CommMonoid A] (u : (ZMod p)ˣ) (ε : ℤ) (f : ZMod p → A) :
    (∏ a ∈ legendreClass p ε, f ((u : ZMod p)*a)) =
      ∏ b ∈ legendreClass p (quadraticChar (ZMod p) u * ε), f b := by
  classical
  let g (b : ZMod p) := if quadraticChar (ZMod p) b = quadraticChar (ZMod p) u * ε then f b else 1
  have hu : quadraticChar (ZMod p) u ≠ 0 := quadraticChar_eq_zero_iff.not.mpr u.ne_zero
  have hperm := Equiv.prod_comp u.mulLeft g
  rw [legendreClass, legendreClass, prod_filter, prod_filter]
  apply Eq.trans _ hperm
  apply prod_congr rfl
  intro a _
  change (if quadraticChar (ZMod p) a = ε then _ else _) = g ((u : ZMod p)*a)
  simp only [g, map_mul, mul_right_inj' hu]

/-- The Gaussian period associated with one quadratic sign. -/
def quadraticPeriod (p : ℕ) [Fact p.Prime] (ε : ℤ) : ℂ :=
  ∑ a ∈ legendreClass p ε, ZMod.stdAddChar a

/-- The two quadratic periods sum to −1. -/
theorem quadraticPeriod_add (p : ℕ) [Fact p.Prime] : quadraticPeriod p 1 + quadraticPeriod p (-1) = -1 := by
  have hz : ∑ a : ZMod p, ZMod.stdAddChar a = 0 := by
    simpa using AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  have h := sum_eq_zero_add_legendreClasses (fun a : ZMod p => ZMod.stdAddChar a)
  rw [hz, AddChar.map_zero_eq_one] at h
  unfold quadraticPeriod
  linear_combination -h

/-- Their difference recovers the standard Gauss sum of the Legendre character. -/
theorem quadraticPeriod_sub (p : ℕ) [Fact p.Prime] :
    quadraticPeriod p 1 - quadraticPeriod p (-1) = DirichletLFunctions.gaussSum (legendreCharacter p) 1 := by
  have h (ε : ℤ) : (∑ a ∈ legendreClass p ε, legendreCharacter p a * ZMod.stdAddChar a) =
      (ε : ℂ) * quadraticPeriod p ε := by
    rw [quadraticPeriod, mul_sum]
    apply sum_congr rfl
    intro a ha
    change ((quadraticChar (ZMod p) a : ℤ) : ℂ) * _ = _
    rw [(mem_filter.mp ha).2]
  rw [gaussSum_one_eq_mathlib, _root_.gaussSum, sum_eq_zero_add_legendreClasses, h, h]
  simp [legendreCharacter, sub_eq_add_neg]

/-- The two periods with the sign of the square root fixed by the standard additive character. -/
theorem quadraticPeriod_values (hp : p ≠ 2) :
    let τ := (if p % 4 = 1 then 1 else I) * (Real.sqrt p : ℂ)
    quadraticPeriod p 1 = (-1 + τ)/2 ∧ quadraticPeriod p (-1) = (-1 - τ)/2 := by
  intro τ
  have ha := quadraticPeriod_add p
  have hd := (quadraticPeriod_sub p).trans (legendreGaussSum_one_eq hp)
  change quadraticPeriod p 1 - quadraticPeriod p (-1) = τ at hd
  constructor
  · linear_combination (ha + hd)/2
  · linear_combination (ha - hd)/2

end AnalyticNumberTheory.ExponentialSums

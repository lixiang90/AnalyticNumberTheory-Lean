import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Exact magnitudes of complete quadratic exponential sums

For a unit leading coefficient, squaring the modulus leaves only the shifts
annihilated by two. Odd moduli give a single contribution. At an even modulus
the zero shift and the half-period either add or cancel, depending on the
linear coefficient.
-/

noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace AnalyticNumberTheory.ExponentialSums

variable {q : ℕ} [NeZero q]

/-- The complete sum of exp(2πi(ax²+bx)/q) over residue classes modulo q. -/
def completeQuadraticSum (a b : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (a * x ^ 2 + b * x)

/-- Squaring the norm and differencing restricts the remaining sum to 2ah = 0. -/
theorem completeQuadraticSum_norm_sq_fourier (a b : ZMod q) :
    ((‖completeQuadraticSum a b‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ h ∈ univ.filter (fun h : ZMod q => 2 * a * h = 0),
        ZMod.stdAddChar (a * h ^ 2 + b * h) := by
  let P (x : ZMod q) := a * x ^ 2 + b * x
  let F (x : ZMod q) := ZMod.stdAddChar (P x)
  have hconj (t : ZMod q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hterm (y h : ZMod q) : F (y + h) * conj (F y) =
      ZMod.stdAddChar (P h) * ZMod.stdAddChar (y * (2 * a * h)) := by
    simp only [F, hconj, ← AddChar.map_add_eq_mul]
    apply congrArg ZMod.stdAddChar
    dsimp only [P]
    ring
  have hshift (y : ZMod q) : (∑ x, F x * conj (F y)) = ∑ h, F (y + h) * conj (F y) :=
    (Equiv.sum_comp (Equiv.addLeft y) (fun x => F x * conj (F y))).symm
  calc
    _ = (∑ x, F x) * conj (∑ y, F y) := by
      simpa only [completeQuadraticSum, F, P, Complex.ofReal_pow] using
        (Complex.mul_conj' (completeQuadraticSum a b)).symm
    _ = ∑ y, ∑ h, F (y + h) * conj (F y) := by rw [map_sum, mul_sum]; simp_rw [sum_mul, hshift]
    _ = ∑ h, ZMod.stdAddChar (P h) * (∑ y, ZMod.stdAddChar (y * (2 * a * h))) := by
      simp_rw [hterm]
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      split_ifs <;> simp [P, mul_comm]

omit [NeZero q] in
private theorem two_mul_kernel {a : ZMod q} (ha : IsUnit a) (h : ZMod q) :
    2 * a * h = 0 ↔ h = 0 ∨ 2 * h.val = q := by
  have hh : 2 * a * h = 0 ↔ 2 * h = 0 := by
    rw [show 2 * a * h = a * (2 * h) by ring]
    simpa only [mul_zero] using (ha.mul_right_inj (b := 2 * h) (c := 0))
  rw [hh, two_mul, ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_iff]

/-- At an odd modulus, every linear twist of a quadratic with unit leading coefficient
has magnitude √q. -/
theorem norm_completeQuadraticSum_of_odd (hq : Odd q) {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    ‖completeQuadraticSum a b‖ = Real.sqrt q := by
  have hz : univ.filter (fun h : ZMod q => 2 * a * h = 0) = {0} := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_singleton, two_mul_kernel ha]
    exact or_iff_left fun he => hq.not_two_dvd_nat ⟨h.val, he.symm⟩
  have H := completeQuadraticSum_norm_sq_fourier a b
  rw [hz] at H
  have hs : ‖completeQuadraticSum a b‖ ^ 2 = (q : ℝ) := by
    exact_mod_cast (by simpa using H : ((‖completeQuadraticSum a b‖ ^ 2 : ℝ) : ℂ) = (q : ℂ))
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

private theorem stdAddChar_half_mul (m : ℕ) [NeZero m] (k : ℕ) :
    ZMod.stdAddChar ((m * k : ℕ) : ZMod (2 * m)) = (-1 : ℂ) ^ k := by
  have hm : ZMod.stdAddChar (m : ZMod (2 * m)) = -1 := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast NeZero.ne m]
  have hcast : ((m * k : ℕ) : ZMod (2 * m)) = k • (m : ZMod (2 * m)) := by
    simp [nsmul_eq_mul, mul_comm]
  rw [hcast, AddChar.map_nsmul_eq_pow, hm]

/-- At q = 2m and a unit leading coefficient a, the magnitude is √(2q) when
am+b is even and zero when am+b is odd. This also covers q = 2. -/
theorem norm_completeQuadraticSum_of_even (m : ℕ) [NeZero m] (a b : ℕ) (ha : a.Coprime (2 * m)) :
    ‖completeQuadraticSum (a : ZMod (2 * m)) b‖ =
      if Even (a * m + b) then Real.sqrt (2 * (2 * m : ℝ)) else 0 := by
  have hm : 0 < m := NeZero.pos m
  have hlt : m < 2 * m := by omega
  have hu := (ZMod.isUnit_iff_coprime a (2 * m)).mpr ha
  have hval := ZMod.val_natCast_of_lt hlt
  have hne : (m : ZMod (2 * m)) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hval
    omega
  have hz : univ.filter (fun h : ZMod (2 * m) => 2 * (a : ZMod (2 * m)) * h = 0) = {0, (m : ZMod (2 * m))} := by
    ext h
    simp only [mem_filter, mem_univ, true_and, two_mul_kernel hu, mem_insert, mem_singleton]
    apply or_congr_right
    constructor
    · intro he
      apply ZMod.val_injective (2 * m)
      rw [hval]
      omega
    · rintro rfl
      rw [hval]
  have hphase : ZMod.stdAddChar ((a : ZMod (2 * m)) * (m : ZMod (2 * m)) ^ 2 + (b : ZMod (2 * m)) * (m : ZMod (2 * m))) =
      (-1 : ℂ) ^ (a * m + b) := by
    rw [← stdAddChar_half_mul m]
    apply congrArg ZMod.stdAddChar
    push_cast
    ring
  have H := completeQuadraticSum_norm_sq_fourier (a : ZMod (2 * m)) b
  rw [hz, sum_pair hne.symm] at H
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, AddChar.map_zero_eq_one, hphase,
    Nat.cast_mul, Nat.cast_ofNat] at H
  by_cases h : Even (a * m + b)
  · rw [ite_eq_left h]
    rw [h.neg_one_pow] at H
    have hc : ((‖completeQuadraticSum (a : ZMod (2 * m)) b‖ ^ 2 : ℝ) : ℂ) = 2 * (2 * (m : ℂ)) := H.trans (by ring)
    have hs : ‖completeQuadraticSum (a : ZMod (2 * m)) b‖ ^ 2 = 2 * (2 * m : ℝ) := by exact_mod_cast hc
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  · rw [ite_eq_right h]
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, add_neg_cancel, mul_zero] at H
    have hs : ‖completeQuadraticSum (a : ZMod (2 * m)) b‖ ^ 2 = 0 := by exact_mod_cast H
    exact (sq_eq_zero_iff.mp hs)

end AnalyticNumberTheory.ExponentialSums

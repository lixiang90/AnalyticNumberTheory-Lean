import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import AnalyticNumberTheory.ExponentialSums.CompleteQuadraticSums

/-! # Divisor reduction of quadratic exponential sums

For modulus gd and leading coefficient ga, translation by d detects
whether g divides the linear coefficient. If both coefficients are
multiples of g, equal contributions on the fibers of reduction recover
the full complex sum at modulus d.
-/

noncomputable section

open Finset
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.ExponentialSums

/-- The standard additive character at a multiple g of the frequency descends
from modulus gd to modulus d. -/
theorem stdAddChar_mul_comp_reduction (g d : ℕ) [NeZero g] [NeZero d] (t : ZMod (g * d)) :
    ZMod.stdAddChar ((g : ZMod (g * d)) * t) =
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_left d g) (ZMod d) t) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective t
  rw [map_intCast (ZMod.castHom (dvd_mul_left d g) (ZMod d)) n, ← Int.cast_natCast g,
    ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [show (g : ℂ) ≠ 0 by exact_mod_cast NeZero.ne g,
    show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]

/-- Removing a common factor of both coefficients and the modulus multiplies
the reduced quadratic sum by that factor, including its complex phase. -/
theorem completeQuadraticSum_scale (g d a b : ℕ) [NeZero g] [NeZero d] :
    completeQuadraticSum ((g * a : ℕ) : ZMod (g * d)) ((g * b : ℕ) : ZMod (g * d)) =
      (g : ℂ) * completeQuadraticSum (a : ZMod d) b := by
  let π := ZMod.castHom (dvd_mul_left d g) (ZMod d)
  let W (y : ZMod d) := ZMod.stdAddChar ((a : ZMod d) * y ^ 2 + (b : ZMod d) * y)
  have ht (x : ZMod (g * d)) :
      ZMod.stdAddChar (((g * a : ℕ) : ZMod (g * d)) * x ^ 2 + ((g * b : ℕ) : ZMod (g * d)) * x) =
        W (π x) := by
    simp only [Nat.cast_mul]
    rw [show (g : ZMod (g * d)) * a * x ^ 2 + (g : ZMod (g * d)) * b * x =
      (g : ZMod (g * d)) * ((a : ZMod (g * d)) * x ^ 2 + (b : ZMod (g * d)) * x) by ring,
      stdAddChar_mul_comp_reduction]
    simp [W, π]
  unfold completeQuadraticSum
  simp_rw [ht]
  simpa only [nsmul_eq_mul, W, π] using sum_residues_comp_reduction g d W

/-- If a factor g of the leading coefficient and the modulus fails to divide
the linear coefficient, translation by d forces the complete sum to vanish. -/
theorem completeQuadraticSum_eq_zero_of_not_dvd (g d a b : ℕ) [NeZero g] [NeZero d]
    (hb : ¬ g ∣ b) :
    completeQuadraticSum ((g * a : ℕ) : ZMod (g * d)) b = 0 := by
  let F (x : ZMod (g * d)) := ZMod.stdAddChar (((g * a : ℕ) : ZMod (g * d)) * x ^ 2 + (b : ZMod (g * d)) * x)
  let ζ := ZMod.stdAddChar (((b * d : ℕ) : ZMod (g * d)))
  have hgd : (g : ZMod (g * d)) * (d : ZMod (g * d)) = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  have hz : ζ ≠ 1 := by
    intro he
    have hx : ((b * d : ℕ) : ZMod (g * d)) = 0 := ZMod.injective_stdAddChar
      (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    exact hb ((mul_dvd_mul_iff_right (NeZero.ne d)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hx))
  have hshift (x : ZMod (g * d)) : F (d + x) = ζ * F x := by
    simp only [F, ζ, ← AddChar.map_add_eq_mul, Nat.cast_mul]
    apply congrArg ZMod.stdAddChar
    calc
      _ = (b : ZMod (g * d)) * d + ((g : ZMod (g * d)) * a * x ^ 2 + (b : ZMod (g * d)) * x) +
        ((g : ZMod (g * d)) * d) * ((a : ZMod (g * d)) * (2 * x + d)) := by ring
      _ = _ := by rw [hgd, zero_mul, add_zero]
  have hi := Equiv.sum_comp (Equiv.addLeft (d : ZMod (g * d))) F
  change (∑ x, F (d + x)) = ∑ x, F x at hi
  simp_rw [hshift] at hi
  rw [← mul_sum] at hi
  exact eq_zero_of_mul_eq_self_left hz hi

/-- For a unit leading coefficient, even moduli select exactly one parity of
the linear coefficient. At odd moduli all linear coefficients have the same norm. -/
theorem norm_completeQuadraticSum_of_coprime {q : ℕ} [NeZero q] (a b : ℕ) (ha : a.Coprime q) :
    ‖completeQuadraticSum (a : ZMod q) b‖ =
      if Odd q then Real.sqrt q
      else if Even (q / 2 + b) then Real.sqrt (2 * (q : ℝ)) else 0 := by
  by_cases ho : Odd q
  · rw [ite_eq_left ho, norm_completeQuadraticSum_of_odd ho ((ZMod.isUnit_iff_coprime a q).mpr ha)]
  · rw [ite_eq_right ho]
    obtain ⟨m, rfl⟩ := (Nat.not_odd_iff_even.mp ho).two_dvd
    have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by simp [hm])⟩
    have haodd : Odd a := (Nat.Coprime.of_dvd_right (dvd_mul_right 2 m) ha).odd_of_right
    simpa [Nat.even_add, Nat.even_mul, Nat.not_even_iff_odd.mpr haodd] using
      norm_completeQuadraticSum_of_even m a b ha

private theorem congr_modulus {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) (a b : ℕ) :
    completeQuadraticSum (a : ZMod u) b = completeQuadraticSum (a : ZMod v) b := by
  subst v
  rfl

/-- For arbitrary coefficients let g = gcd(a,q), d = q/g. The sum vanishes
unless g divides b. After division its magnitude is g√d for odd d, and for
even d it is g√(2d) or zero according to the parity of d/2+b/g. -/
theorem norm_completeQuadraticSum_gcd {q : ℕ} [NeZero q] (a b : ℕ) :
    let g := a.gcd q
    let d := q / g
    ‖completeQuadraticSum (a : ZMod q) b‖ =
      if g ∣ b then (g : ℝ) * (if Odd d then Real.sqrt d
        else if Even (d / 2 + b / g) then Real.sqrt (2 * (d : ℝ)) else 0) else 0 := by
  intro g d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a (NeZero.pos q)
  have : NeZero g := ⟨hg.ne'⟩
  have hdvd : g ∣ q := Nat.gcd_dvd_right a q
  have : NeZero d := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdvd) hg).ne'⟩
  have hq : g * d = q := Nat.mul_div_cancel' hdvd
  have ha : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)
  have hcop : (a / g).Coprime d := Nat.coprime_div_gcd_div_gcd hg
  by_cases hb : g ∣ b
  · rw [ite_eq_left hb]
    have h := completeQuadraticSum_scale g d (a / g) (b / g)
    rw [Nat.mul_div_cancel' hb, ha] at h
    rw [← congr_modulus hq a b, h, norm_mul, Complex.norm_natCast, norm_completeQuadraticSum_of_coprime _ _ hcop]
  · rw [ite_eq_right hb]
    have h := completeQuadraticSum_eq_zero_of_not_dvd g d (a / g) b hb
    rw [ha] at h
    rw [← congr_modulus hq a b, h, norm_zero]

end AnalyticNumberTheory.ExponentialSums

import AnalyticNumberTheory.AnalyticTools.EntireFunctions.PolynomialGrowth
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization

/-! # Exact order of the exponential of an entire function -/

noncomputable section
open Complex Filter Metric
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- If exp(g) has order at most ρ and g is entire, then g is a polynomial
of degree at most the integer part of ρ. -/
theorem exists_polynomial_of_exp_order {g : ℂ → ℂ} {ρ : ℝ} (hg : Differentiable ℂ g)
    (hρ : 0 ≤ ρ) (h : EntireOrderLe (fun z => exp (g z)) ρ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ Nat.floor ρ ∧ ∀ z, g z = Q.eval z := by
  obtain ⟨α,hα,hlt⟩ := exists_between (Nat.lt_floor_add_one ρ)
  obtain ⟨C,_,hC⟩ := (h.finiteType_of_lt hα (hρ.trans hα.le)).2
  refine exists_polynomial_of_re_le_rpow (C := C) hg (hρ.trans hα.le) hlt ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  refine ⟨r,le_rfl,fun z hz => ?_⟩
  rw [mem_sphere, dist_zero_right] at hz
  have hd := hC z (hr.trans hz.ge)
  rwa [norm_exp, Real.exp_le_exp, hz] at hd

/-- The exact order of exp(Q) is the degree of Q. The constant case gives zero. -/
theorem exactOrder_exp_polynomial (Q : Polynomial ℂ) :
    exactOrder (fun z => exp (Q.eval z)) = Q.natDegree := by
  have h := (entireFiniteType_exp_polynomial Q).entireOrderLe
  have hf := h.hasFiniteOrder (Nat.cast_nonneg _)
  refine le_antisymm (exactOrder_le (Nat.cast_nonneg _) h) ?_
  have hn := exactOrder_nonneg (fun z => exp (Q.eval z))
  obtain ⟨R,hr,hR⟩ := exists_polynomial_of_exp_order Q.differentiable hn
    (entireOrderLe_exactOrder hf)
  have he : Q = R := Polynomial.funext hR
  exact (Nat.cast_le.mpr ((congrArg Polynomial.natDegree he).le.trans hr)).trans (Nat.floor_le hn)

/-- An entire exponent yields a finite-order exponential precisely when it is
polynomial. The polynomial degree then recovers the exact order. -/
theorem hasFiniteOrder_exp_iff {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    HasFiniteOrder (fun z => exp (g z)) ↔
      ∃ Q : Polynomial ℂ, ∀ z, g z = Q.eval z := by
  constructor
  · rintro ⟨ρ,hρ,h⟩
    obtain ⟨Q,_,hQ⟩ := exists_polynomial_of_exp_order hg hρ h
    exact ⟨Q,hQ⟩
  · rintro ⟨Q,hQ⟩
    simp_rw [hQ]
    exact (entireFiniteType_exp_polynomial Q).entireOrderLe.hasFiniteOrder (Nat.cast_nonneg _)

/-- The iterated exponential is an entire function of infinite order. -/
theorem not_hasFiniteOrder_exp_exp : ¬ HasFiniteOrder (fun z => exp (exp z)) := by
  intro h
  obtain ⟨Q,hQ⟩ := (hasFiniteOrder_exp_iff differentiable_exp).mp h
  have he : exp = fun z => Q.eval z := funext hQ
  have ho := exactOrder_cexp
  rw [he,exactOrder_polynomial] at ho
  exact zero_ne_one ho

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

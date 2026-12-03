import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicMeans

/-! # Differentiating quadratic harmonic smoothing at real endpoints -/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem hasDerivAt_clipped_sq (z : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2*max z 0) z := by
  have hs (a : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*a) a := by
    simpa using hasDerivAt_pow 2 a
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_right ht.le]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      intro t ht
      change t ≤ 0 at ht
      simp [max_eq_right ht]
    · have hh : HasDerivAt (fun t : ℝ => t^2) 0 0 := by simpa using hs 0
      apply hh.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro t ht
      change 0 ≤ t at ht
      rw [max_eq_left ht]
  · rw [max_eq_left h.le]
    apply (hs z).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    rw [max_eq_left ht.le]

private theorem sum_clipped_ramps (G : ℝ → ℕ → ℝ) (hG : ∀ n, G 0 n = 0)
    {y : ℝ} (hy : 0 < y) {K : ℕ} (hK : ⌊y⌋₊ ≤ K) :
    (∑ n ∈ Icc 1 K, G (max (1-(n : ℝ)/y) 0) n) =
      ∑ n ∈ Icc 1 ⌊y⌋₊, G (1-(n : ℝ)/y) n := by
  calc
    _ = ∑ n ∈ Icc 1 ⌊y⌋₊, G (max (1-(n : ℝ)/y) 0) n := by
      symm
      apply sum_subset (Icc_subset_Icc_right hK)
      intro n hn hout
      have hlow := (mem_Icc.mp hn).1
      have hny : y < (n : ℝ) := (Nat.floor_lt hy.le).1 (by simp only [mem_Icc] at hout; omega)
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hy).2 hny.le)), hG]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one hy).2 ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hy.le))))]

/-- Quadratic vanishing makes the harmonic Riesz mean differentiable even when
the moving cutoff passes an integer. -/
theorem hasDerivAt_quadraticHarmonicSum {y : ℝ} (hy : 0 < y) :
    HasDerivAt quadraticHarmonicSum
      (2*(⌊y⌋₊ : ℝ)/y^2 - (⌊y⌋₊ : ℝ)*((⌊y⌋₊ : ℝ)+1)/y^3) y := by
  let K := ⌊y⌋₊+1
  have hK : y < (K : ℝ) := by simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
  have hlocal : quadraticHarmonicSum =ᶠ[𝓝 y]
      fun t => ∑ n ∈ Icc 1 K, (max (1-(n : ℝ)/t) 0)^2/(n : ℝ) := by
    filter_upwards [lt_mem_nhds hy, gt_mem_nhds hK] with t ht₀ ht
    exact (sum_clipped_ramps (fun u n => u^2/(n : ℝ)) (fun n => by simp) ht₀
      ((Nat.floor_lt ht₀.le).2 ht).le).symm
  have each (n : ℕ) (hn : n ∈ Icc 1 K) : HasDerivAt (fun t : ℝ => (max (1-(n : ℝ)/t) 0)^2/(n : ℝ))
      (2*max (1-(n : ℝ)/y) 0/y^2) y := by
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have hc : HasDerivAt (fun t : ℝ => 1-(n : ℝ)/t) ((n : ℝ)/y^2) y := by
      simpa [id, neg_div] using ((hasDerivAt_const y (n : ℝ)).fun_div (hasDerivAt_id y) hy.ne').const_sub 1
    have hcomp := (hasDerivAt_clipped_sq (1-(n : ℝ)/y)).comp (h := fun t : ℝ => 1-(n : ℝ)/t) y hc
    have hh := hcomp.div_const (n : ℝ)
    exact hh.congr_deriv (by field_simp)
  apply ((HasDerivAt.fun_sum each).congr_of_eventuallyEq hlocal).congr_deriv
  rw [sum_clipped_ramps (fun u _ => 2*u/y^2) (fun _ => by simp) hy (by dsimp [K]; omega)]
  have he (n : ℕ) : 2*(1-(n : ℝ)/y)/y^2 = 2/y^2 - 2*(n : ℝ)/y^3 := by field_simp
  simp_rw [he]
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul,
    ← sum_div, ← mul_sum, sum_initial_natCast_real]
  field_simp

end AnalyticNumberTheory.AnalyticTools.Summation

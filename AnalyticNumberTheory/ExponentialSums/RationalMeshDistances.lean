import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import AnalyticNumberTheory.ExponentialSums.LinearAndWeyl
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Reciprocal distances along a rational mesh

An integer frequency divided by q may be replaced by its least
nonnegative residue when measuring distance to the integers. The two
sides of the mesh are bounded by two harmonic sums. The reciprocal at
distance zero is interpreted as zero, so coincident points are omitted.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.ExponentialSums

variable {q : ℕ} [NeZero q]

/-- The distance to the nearest integer on a rational mesh only depends on the residue of the numerator. -/
theorem distToInt_int_div_eq_residue (k : ℤ) :
    distToInt ((k : ℝ)/q) = distToInt ((((k : ZMod q).val : ℕ) : ℝ)/q) := by
  rw [distToInt_eq_min, distToInt_eq_min, Int.fract_div_intCast_eq_div_intCast_mod,
    Int.fract_div_natCast_eq_div_natCast_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hc : ((k % q : ℤ) : ℝ) = (((k : ZMod q).val : ℕ) : ℝ) := by
    exact_mod_cast (ZMod.val_intCast (n := q) k).symm
  rw [hc]

private theorem sum_inv_val_eq_harmonic :
    (∑ a : ZMod q, (a.val : ℝ)⁻¹) = (harmonic (q-1) : ℝ) := by
  have he : range q = insert 0 (Icc 1 (q-1)) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    have := NeZero.pos q
    omega
  rw [sum_residues_eq_range]
  calc
    _ = ∑ n ∈ range q, (n : ℝ)⁻¹ := sum_congr rfl fun n hn => by rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]
    _ = _ := by
      rw [he, sum_insert (by simp), harmonic_eq_sum_Icc]
      simp only [Nat.cast_zero, inv_zero, zero_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- The sum of the inverse distances over the residue mesh is at most twice q times its harmonic sum. -/
theorem sum_inv_distToInt_grid_le :
    (∑ a : ZMod q, (distToInt ((a.val : ℝ)/q))⁻¹) ≤ 2*(q : ℝ)*(harmonic (q-1) : ℝ) := by
  have ht (a : ZMod q) : (distToInt ((a.val : ℝ)/q))⁻¹ ≤
      (q : ℝ)*(a.val : ℝ)⁻¹ + (q : ℝ)*((-a).val : ℝ)⁻¹ := by
    rw [distToInt_div_natCast, Nat.mod_eq_of_lt a.val_lt]
    by_cases ha : a = 0
    · simp [ha]
    · let : NeZero a := ⟨ha⟩
      rw [ZMod.val_neg_of_ne_zero, inv_div, div_eq_mul_inv]
      rcases le_total a.val (q-a.val) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
  have hn : (∑ a : ZMod q, ((-a).val : ℝ)⁻¹) = ∑ a : ZMod q, (a.val : ℝ)⁻¹ :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => (a.val : ℝ)⁻¹)
  calc
    _ ≤ _ := sum_le_sum fun a _ => ht a
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hn, sum_inv_val_eq_harmonic]; ring

/-- Every grid point has the same harmonic bound for the reciprocal distances to all other points. -/
theorem sum_inv_distToInt_sub_grid_le (k : ℤ) :
    (∑ a : ZMod q, (distToInt ((k : ℝ)/q-(a.val : ℝ)/q))⁻¹) ≤ 2*(q : ℝ)*(harmonic (q-1) : ℝ) := by
  let F (b : ZMod q) := (distToInt ((b.val : ℝ)/q))⁻¹
  have ht (a : ZMod q) : (distToInt ((k : ℝ)/q-(a.val : ℝ)/q))⁻¹ = F ((k : ZMod q)-a) := by
    rw [← sub_div, ← Int.cast_natCast a.val, ← Int.cast_sub, distToInt_int_div_eq_residue]
    simp only [F, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [ht]
  have he := Equiv.sum_comp ((Equiv.neg (ZMod q)).trans (Equiv.addLeft (k : ZMod q))) F
  change (∑ a : ZMod q, F ((k : ZMod q) + -a)) = ∑ a : ZMod q, F a at he
  simpa only [sub_eq_add_neg, he] using (show (∑ a, F a) ≤ _ from sum_inv_distToInt_grid_le)

end AnalyticNumberTheory.ExponentialSums

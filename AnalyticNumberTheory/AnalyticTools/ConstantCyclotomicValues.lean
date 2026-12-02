import AnalyticNumberTheory.AnalyticTools.CyclotomicResultants

/-! # Real constant values on primitive roots of unity -/

noncomputable section

open Polynomial
open scoped Polynomial

namespace AnalyticNumberTheory.AnalyticTools

/-- A real number attained by an integral polynomial at every primitive q-th
root is an integer. Subtracting its floor would otherwise give a nonzero
integral resultant of absolute value strictly below one. -/
theorem integer_of_constant_cyclotomic_values {q : ℕ} [NeZero q] (P : ℤ[X]) {x : ℝ}
    (h : ∀ u : (ZMod q)ˣ, (P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u:ZMod q)) = (x:ℂ)) :
    ∃ n : ℤ, (n:ℝ) = x := by
  let n := ⌊x⌋
  refine ⟨n,?_⟩
  by_contra hn
  have hpos : 0 < x-(n:ℝ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) hn)
  have hlt : x-(n:ℝ) < 1 := by linarith only [Int.lt_floor_add_one x]
  let Q : ℤ[X] := P-C n
  have he (u : (ZMod q)ˣ) :
      (Q.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u:ZMod q)) = ((x-n : ℝ):ℂ) := by
    simp only [Q,Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C,h,Int.coe_castRingHom,Complex.ofReal_sub,Complex.ofReal_intCast]
  obtain ⟨u,hu⟩ := exists_unit_one_le_norm_cyclotomic_eval Q (fun u => by rw [he,Complex.ofReal_ne_zero]; exact hpos.ne')
  rw [he,Complex.norm_of_nonneg hpos.le] at hu
  exact (not_lt_of_ge hu) hlt

end AnalyticNumberTheory.AnalyticTools

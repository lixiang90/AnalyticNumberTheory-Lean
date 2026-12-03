import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! # Complementary divisors with real cutoffs -/

open Finset

namespace AnalyticNumberTheory.DivisorProblems

/-- Divisors of n above Q correspond bijectively to divisors l up to x/Q with
l Q < n. The strict endpoint at Q is preserved for arbitrary real cutoffs. -/
theorem card_large_divisors_eq_complementary {n : ℕ} (hn : 0 < n) {x Q : ℝ}
    (hQ : 0 < Q) (hnx : (n : ℝ) ≤ x) :
    ((Ioc ⌊Q⌋₊ ⌊x⌋₊).filter (fun q => q ∣ n)).card =
      ((Icc 1 ⌊x/Q⌋₊).filter (fun l => l ∣ n ∧ (l : ℝ)*Q < n)).card := by
  classical
  have product (k : ℕ) (hk : k ∣ n) : ((n/k : ℕ) : ℝ)*(k : ℝ)=n := by
    exact_mod_cast Nat.div_mul_cancel hk
  refine card_bij (fun k _ => n/k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hint,hdiv⟩ := mem_filter.mp hk
    have hQL := (Nat.floor_lt hQ.le).mp (mem_Ioc.mp hint).1
    have hk₀ : 0 < k := Nat.pos_of_dvd_of_pos hdiv hn
    have hl₀ := Nat.div_pos (Nat.le_of_dvd hn hdiv) hk₀
    have hlt := (mul_lt_mul_of_pos_left hQL (Nat.cast_pos.mpr hl₀)).trans_eq (product k hdiv)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl₀,Nat.le_floor ((le_div_iff₀ hQ).mpr (hlt.le.trans hnx))⟩,
      Nat.div_dvd_of_dvd hdiv,hlt⟩
  · intro k hk l hl he
    have hk' := Nat.div_div_self (mem_filter.mp hk).2 hn.ne'
    have hl' := Nat.div_div_self (mem_filter.mp hl).2 hn.ne'
    rw [←hk',←hl',he]
  · intro l hl
    obtain ⟨hint,hdiv,hlt⟩ := mem_filter.mp hl
    have hl₀ : 0 < l := (mem_Icc.mp hint).1
    have hQk : Q < ((n/l : ℕ) : ℝ) := by
      apply lt_of_mul_lt_mul_right (a := (l : ℝ))
      · rw [product l hdiv]
        simpa only [mul_comm] using hlt
      · positivity
    refine ⟨n/l,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hQ.le).mpr hQk,
      Nat.le_floor ((Nat.cast_le.mpr (Nat.div_le_self n l)).trans hnx)⟩,Nat.div_dvd_of_dvd hdiv⟩,
      Nat.div_div_self hdiv hn.ne'⟩

end AnalyticNumberTheory.DivisorProblems

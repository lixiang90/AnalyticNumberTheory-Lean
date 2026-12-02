import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-! # Reassembling a bilateral series from its residue classes -/

open Finset

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A bilateral series has the sum of its residue-class sums whenever every class has an unconditional sum. -/
theorem hasSum_int_of_residue_classes {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {f : ℤ → A} {S : ZMod q → A}
    (h : ∀ a : ZMod q, HasSum (fun n : ℤ => f ((a.val : ℤ)+(q : ℤ)*n)) (S a)) :
    HasSum f (∑ a, S a) := by
  classical
  have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
  let Fa (a : ZMod q) (m : ℤ) := if (m : ZMod q)=a then f m else 0
  have hclass (a : ZMod q) : HasSum (Fa a) (S a) := by
    let g (n : ℤ) := (a.val : ℤ)+(q : ℤ)*n
    have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hq (add_left_cancel he)
    have hz (m : ℤ) (hm : m ∉ Set.range g) : Fa a m = 0 := by
      apply ite_eq_right
      intro he
      apply hm
      obtain ⟨n, hn⟩ := (ZMod.intCast_eq_iff q m a).mp he
      exact ⟨n, hn.symm⟩
    apply (hi.hasSum_iff hz).mp
    simpa [Function.comp_def, Fa, g] using h a
  simpa [Fa] using hasSum_sum (s := univ) (fun a _ => hclass a)

end AnalyticNumberTheory.AnalyticTools.Summation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic

/-! # Sums over complete residue systems

Summing a periodic function over a whole number of periods counts each
value with the same multiplicity. All identities work for weights in an
arbitrary additive commutative monoid.
-/

open Finset

namespace AnalyticNumberTheory.AnalyticTools

variable {M : Type*} [AddCommMonoid M]

/-- A sum over a residue ring is the sum over the least nonnegative representatives. -/
theorem sum_residues_eq_range {q : ℕ} [NeZero q] (F : ZMod q → M) :
    ∑ x : ZMod q, F x = ∑ n ∈ range q, F (n : ZMod q) := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun x _ => by simp)
  exact fun n hn => ⟨(n : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩

/-- A periodic weight summed over g full periods gives g copies of a single period. -/
theorem sum_range_full_periods {F : ℕ → M} {d : ℕ} (hF : Function.Periodic F d) (g : ℕ) :
    ∑ n ∈ range (g * d), F n = g • ∑ n ∈ range d, F n := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, sum_range_add, ih, succ_nsmul]
    congr 1
    exact sum_congr rfl fun n _ => by simpa [Nat.add_comm] using hF.nat_mul g n

/-- Reduction from modulus gd to d multiplies the sum of a weight by g. -/
theorem sum_residues_comp_reduction (g d : ℕ) [NeZero g] [NeZero d] (F : ZMod d → M) :
    ∑ x : ZMod (g * d), F (ZMod.castHom (dvd_mul_left d g) (ZMod d) x) =
      g • ∑ y : ZMod d, F y := by
  rw [sum_residues_eq_range, sum_residues_eq_range F]
  simp only [map_natCast]
  exact sum_range_full_periods (F := fun n : ℕ => F n) (d := d) (fun n => by simp) g

end AnalyticNumberTheory.AnalyticTools

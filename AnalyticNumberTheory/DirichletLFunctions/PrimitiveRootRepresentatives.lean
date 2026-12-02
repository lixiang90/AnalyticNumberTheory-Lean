import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters

/-! # Primitive root representatives at a prime

Identify the primitive roots of the prime field with their positive
natural representatives, count them, and select the least one.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- The natural representatives in [1,p) that generate the multiplicative group. -/
def primitiveRootReps (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Ico 1 p).filter (fun n : ℕ => IsPrimitiveRoot (n : ZMod p) (p-1))

/-- Every prime field contains an element of order p−1. -/
theorem exists_primitiveRoot_prime_field (p : ℕ) [Fact p.Prime] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p-1) := by
  obtain ⟨u, hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)] at hu
  exact ⟨u, by rw [← hu, ← orderOf_units (y := u)]; exact IsPrimitiveRoot.orderOf _⟩

/-- Summing a weight over primitive roots in the field is equivalent to summing over the
positive natural representatives. -/
theorem sum_primitiveRoots_eq_sum_reps {A : Type*} [AddCommMonoid A] (F : ZMod p → A) :
    (∑ a ∈ primitiveRoots (p-1) (ZMod p), F a) = ∑ n ∈ primitiveRootReps p, F (n : ZMod p) := by
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  refine sum_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => ZMod.val_injective p h) ?_ (fun _ _ => by simp)
  · intro a ha
    have h := (mem_primitiveRoots hm).mp ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ZMod.val_pos.mpr (h.isUnit hm.ne').ne_zero, a.val_lt⟩, by simpa using h⟩
  · intro n hn
    obtain ⟨hi, hs⟩ := mem_filter.mp hn
    exact ⟨(n : ZMod p), (mem_primitiveRoots hm).mpr hs, ZMod.val_natCast_of_lt (mem_Ico.mp hi).2⟩

/-- Precisely φ(p−1) integers in [1,p) are primitive roots modulo p. -/
theorem card_primitiveRootReps (p : ℕ) [Fact p.Prime] : (primitiveRootReps p).card = (p-1).totient := by
  obtain ⟨g, hg⟩ := exists_primitiveRoot_prime_field p
  have he := sum_primitiveRoots_eq_sum_reps (p := p) (fun _ => (1 : ℕ))
  simpa using he.symm.trans (by simpa using hg.card_primitiveRoots : (∑ _a ∈ primitiveRoots (p-1) (ZMod p), (1 : ℕ)) = (p-1).totient)

private theorem primitiveRootReps_nonempty (p : ℕ) [Fact p.Prime] : (primitiveRootReps p).Nonempty := by
  rw [← card_pos, card_primitiveRootReps]
  exact Nat.totient_pos.mpr (by have := (Fact.out : p.Prime).two_le; omega)

/-- The least positive primitive root modulo p, also defined at p=2. -/
def leastPrimitiveRoot (p : ℕ) [Fact p.Prime] : ℕ :=
  (primitiveRootReps p).min' (primitiveRootReps_nonempty p)

/-- The least primitive root is positive, is below p and has order p−1. -/
theorem leastPrimitiveRoot_spec (p : ℕ) [Fact p.Prime] :
    (0 < leastPrimitiveRoot p ∧ leastPrimitiveRoot p < p) ∧ IsPrimitiveRoot (leastPrimitiveRoot p : ZMod p) (p-1) := by
  have h := mem_filter.mp (show leastPrimitiveRoot p ∈ primitiveRootReps p from min'_mem ..)
  exact ⟨mem_Ico.mp h.1, h.2⟩

/-- A positive integer smaller than the least primitive root does not generate the unit group. -/
theorem not_isPrimitiveRoot_of_lt_leastPrimitiveRoot {n : ℕ} (hn : 0 < n) (hl : n < leastPrimitiveRoot p) :
    ¬ IsPrimitiveRoot (n : ZMod p) (p-1) := by
  intro h
  have hm : n ∈ primitiveRootReps p := mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hl.trans (leastPrimitiveRoot_spec p).1.2⟩, h⟩
  exact hl.not_ge (min'_le _ _ hm)

end AnalyticNumberTheory.DirichletLFunctions

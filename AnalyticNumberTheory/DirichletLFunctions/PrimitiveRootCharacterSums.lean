import AnalyticNumberTheory.DirichletLFunctions.PrimitiveRootRepresentatives
import AnalyticNumberTheory.ExponentialSums.PrimitiveRootPowerSums

/-! # Character sums over primitive roots in a prime field

A character is determined by its value at one generator, which thus
has the same order as the character. Summing its values over all
generators is a reduced power sum at this order.
-/

noncomputable section

open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation at a primitive root preserves the order of every character modulo p. -/
theorem orderOf_character_at_primitiveRoot {g : ZMod p} (hg : IsPrimitiveRoot g (p-1))
    (χ : DirichletCharacter ℂ p) : orderOf (χ g) = orderOf χ := by
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  let : NeZero (p-1) := ⟨hm.ne'⟩
  let ev : DirichletCharacter ℂ p →* ℂ :=
    { toFun := fun η => η g
      map_one' := MulChar.one_apply (hg.isUnit hm.ne')
      map_mul' := fun ψ η => MulChar.mul_apply ψ η g }
  apply orderOf_injective ev _ χ
  intro ψ η he
  change ψ g = η g at he
  apply MulChar.ext
  intro u
  obtain ⟨k, _, hk⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one u.ne_zero)
  rw [← hk, map_pow, map_pow, he]

/-- Every character modulo p has order dividing p−1. -/
theorem orderOf_character_dvd_prime_sub_one (χ : DirichletCharacter ℂ p) : orderOf χ ∣ p-1 := by
  obtain ⟨g, hg⟩ := exists_primitiveRoot_prime_field p
  rw [← orderOf_character_at_primitiveRoot hg χ]
  exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg.pow_eq_one, map_one])

/-- The character sum over primitive roots is φ(p−1) μ(d)/φ(d), for d the order of χ. -/
theorem sum_character_primitiveRootReps (χ : DirichletCharacter ℂ p) :
    (∑ n ∈ primitiveRootReps p, χ n) = ((p-1).totient : ℂ) * ((μ (orderOf χ) : ℂ)/(orderOf χ).totient) := by
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  let : NeZero (p-1) := ⟨hm.ne'⟩
  have hd := orderOf_character_dvd_prime_sub_one χ
  let : NeZero (orderOf χ) := ⟨(Nat.pos_of_dvd_of_pos hd hm).ne'⟩
  obtain ⟨g, hg⟩ := exists_primitiveRoot_prime_field p
  have hξ : IsPrimitiveRoot (χ g) (orderOf χ) := by rw [← orderOf_character_at_primitiveRoot hg χ]; exact IsPrimitiveRoot.orderOf _
  rw [← sum_primitiveRoots_eq_sum_reps (p := p) (F := fun a => χ a), sum_primitiveRoots_eq_sum_unit_powers hg]
  simp only [map_pow]
  exact sum_unit_powers_of_order_dvd hd hξ

end AnalyticNumberTheory.DirichletLFunctions

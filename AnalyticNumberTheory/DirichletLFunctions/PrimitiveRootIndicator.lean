import AnalyticNumberTheory.DirichletLFunctions.PrimitiveRootCharacterSums

/-! # Character expansion of the primitive root indicator

Orthogonality inverts the sum over generators. Grouping the characters
by their exact order yields the usual Möbius-weighted indicator and a
vanishing sum below the least primitive root.
-/

noncomputable section

open Finset
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- The Fourier expansion of the primitive root indicator, with one term per Dirichlet character. -/
theorem primitiveRoot_character_indicator (a : ZMod p) :
    ((p-1).totient : ℂ) * (∑ χ : DirichletCharacter ℂ p,
      ((μ (orderOf χ) : ℂ)/(orderOf χ).totient) * χ a) =
      if IsPrimitiveRoot a (p-1) then ((p-1 : ℕ) : ℂ) else 0 := by
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have he (χ : DirichletCharacter ℂ p) :
      (∑ v ∈ primitiveRoots (p-1) (ZMod p), χ v) =
        ((p-1).totient : ℂ) * ((μ (orderOf χ) : ℂ)/(orderOf χ).totient) :=
    (sum_primitiveRoots_eq_sum_reps (fun v => χ v)).trans (sum_character_primitiveRootReps χ)
  calc
    _ = ∑ χ : DirichletCharacter ℂ p, χ a * conj (∑ v ∈ primitiveRoots (p-1) (ZMod p), χ v) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [he]
      simp only [map_mul, map_div₀, map_intCast, map_natCast]
      ring
    _ = ∑ v ∈ primitiveRoots (p-1) (ZMod p), (if a = v then (p.totient : ℂ) else 0) := by
      simp only [map_sum, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      exact sum_chars_mul_conj_eq a (((mem_primitiveRoots hm).mp hv).isUnit hm.ne')
    _ = _ := by simp [mem_primitiveRoots hm, Nat.totient_prime (Fact.out : p.Prime)]

/-- Any weighted sum over characters may be collected by exact order among the divisors of p−1. -/
theorem sum_characters_group_by_order (W : ℕ → ℂ) (F : DirichletCharacter ℂ p → ℂ) :
    (∑ d ∈ (p-1).divisors, W d * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => orderOf χ = d), F χ) =
      ∑ χ : DirichletCharacter ℂ p, W (orderOf χ) * F χ := by
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hmap : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ p)), orderOf χ ∈ (p-1).divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨orderOf_character_dvd_prime_sub_one χ, hm.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro χ hχ
  rw [(mem_filter.mp hχ).2]

/-- The order-grouped sum is (p−1)/φ(p−1) on primitive roots and zero elsewhere. -/
theorem primitiveRoot_indicator_by_character_order (a : ZMod p) :
    (∑ d ∈ (p-1).divisors, ((μ d : ℂ)/d.totient) *
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => orderOf χ = d), χ a) =
      if IsPrimitiveRoot a (p-1) then ((p-1 : ℕ) : ℂ)/(p-1).totient else 0 := by
  rw [sum_characters_group_by_order]
  have h := primitiveRoot_character_indicator a
  have hm : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hφ : ((p-1).totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  split_ifs at h ⊢
  · exact (eq_div_iff hφ).mpr ((mul_comm ..).trans h)
  · exact (mul_eq_zero.mp h).resolve_left hφ

/-- The Möbius-weighted sums of exact-order characters cancel on the whole initial interval
strictly below the least positive primitive root. -/
theorem sum_character_orders_below_leastPrimitiveRoot (p : ℕ) [Fact p.Prime] :
    (∑ d ∈ (p-1).divisors, ((μ d : ℂ)/d.totient) *
      ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => orderOf χ = d),
        ∑ n ∈ Ico 1 (leastPrimitiveRoot p), χ n) = 0 := by
  rw [sum_characters_group_by_order]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro n hn
  have hh := primitiveRoot_indicator_by_character_order (n : ZMod p)
  rw [sum_characters_group_by_order, ite_eq_right (not_isPrimitiveRoot_of_lt_leastPrimitiveRoot
    (mem_Ico.mp hn).1 (mem_Ico.mp hn).2)] at hh
  exact hh

end AnalyticNumberTheory.DirichletLFunctions

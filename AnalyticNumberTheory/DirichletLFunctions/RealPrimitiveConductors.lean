import AnalyticNumberTheory.DirichletLFunctions.PrimePowerCharacterFactors
import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters

/-! # Conductors and counts of real primitive characters

The local character isomorphism restricts to real primitive characters. Thus
real primitive characters exist precisely for odd squarefree parts with dyadic
exponent zero, two, or three. There are two choices at exponent three and one
at each of the other admissible local factors.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Real primitive complex Dirichlet characters of modulus q. -/
abbrev RealPrimitiveCharacter (q : ℕ) := {χ : DirichletCharacter ℂ q // IsReal χ ∧ χ.IsPrimitive}

/-- Number of real primitive characters of a fixed modulus. -/
def realPrimitiveCharCount (q : ℕ) : ℕ := Fintype.card (RealPrimitiveCharacter q)

/-- Reality is equivalent to reality of every prime-power component. -/
theorem isReal_iff_primePower_components {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    IsReal χ ↔ ∀ p, IsReal ((primePowerCharacterEquiv q).symm χ p) := by
  let E := primePowerCharacterEquiv q
  simp only [isReal_iff_sq_eq_one]
  constructor
  · intro h p
    have h' := congrArg (fun ξ : DirichletCharacter ℂ q => E.symm ξ p) h
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply] using h'
  · intro h
    apply E.symm.injective
    rw [map_pow, map_one]
    exact funext h

/-- Real primitive characters correspond bijectively to independently chosen
real primitive characters of all exact prime-power factors. -/
def realPrimitiveLocalEquiv (q : ℕ) [NeZero q] :
    RealPrimitiveCharacter q ≃ ((p : q.primeFactors) → RealPrimitiveCharacter ((p:ℕ)^q.factorization p)) := by
  let E := primePowerCharacterEquiv q
  refine {
    toFun := fun χ p => ⟨E.symm χ.val p, (isReal_iff_primePower_components _).mp χ.property.1 p,
      (isPrimitive_iff_primePower_components _).mp χ.property.2 p⟩
    invFun := fun f => ⟨E (fun p => (f p).val), ?_, ?_⟩
    left_inv := fun χ => Subtype.ext (E.apply_symm_apply χ.val)
    right_inv := ?_ }
  · apply (isReal_iff_primePower_components _).mpr
    change ∀ p, IsReal (E.symm (E _) p)
    rw [E.symm_apply_apply]
    exact fun p => (f p).property.1
  · apply (isPrimitive_iff_primePower_components _).mpr
    change ∀ p, (E.symm (E _) p).IsPrimitive
    rw [E.symm_apply_apply]
    exact fun p => (f p).property.2
  · intro f
    funext p
    apply Subtype.ext
    exact congrFun (E.symm_apply_apply (fun i => (f i).val)) p

/-- The real primitive character count factors exactly over the prime powers
of the modulus, including the empty product at q = 1. -/
theorem realPrimitiveCharCount_eq_prod_primePowers (q : ℕ) [NeZero q] :
    realPrimitiveCharCount q = ∏ p : q.primeFactors, realPrimitiveCharCount ((p:ℕ)^q.factorization p) := by
  simpa only [realPrimitiveCharCount, Fintype.card_pi] using Fintype.card_congr (realPrimitiveLocalEquiv q)

/-- A count is positive precisely when a real primitive character exists. -/
theorem realPrimitiveCharCount_pos_iff (q : ℕ) :
    0 < realPrimitiveCharCount q ↔ ∃ χ : DirichletCharacter ℂ q, IsReal χ ∧ χ.IsPrimitive :=
  Fintype.card_pos_iff.trans nonempty_subtype

private theorem odd_prime_count {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : realPrimitiveCharCount p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let c : RealPrimitiveCharacter p := ⟨legendreCharacter p, legendreCharacter_real_primitive h₂⟩
  let : Unique (RealPrimitiveCharacter p) :=
    ⟨⟨c⟩, fun χ => Subtype.ext ((real_primitive_prime_iff_legendre h₂ χ.val).mp χ.property)⟩
  exact Fintype.card_unique

private theorem dyadic_counts : realPrimitiveCharCount 4 = 1 ∧ realPrimitiveCharCount 8 = 2 := by
  have hfull (q : ℕ) (H : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → IsReal χ) :
      realPrimitiveCharCount q = primitiveCharCount q :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun χ => ⟨And.right, fun hp => ⟨H χ hp,hp⟩⟩)
  constructor
  · rw [hfull 4 (fun χ hp => (isPrimitive_four_iff_eq χ).mp hp ▸ isReal_intCast_character ZMod.χ₄)]
    simpa using primitiveCharCount_prime_pow_add_two Nat.prime_two 0
  · rw [hfull 8]
    · simpa using primitiveCharCount_prime_pow_add_two Nat.prime_two 1
    · intro χ hp
      rcases (isPrimitive_eight_iff_eq χ).mp hp with rfl | rfl
      · exact isReal_intCast_character ZMod.χ₈
      · exact isReal_intCast_character ZMod.χ₈'

/-- Complete local count at a prime power of positive exponent. -/
theorem realPrimitiveCharCount_prime_power {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    realPrimitiveCharCount (p^a) =
      if p = 2 then (if a = 2 then 1 else if a = 3 then 2 else 0) else if a = 1 then 1 else 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  by_cases h : p=2
  · subst p
    rw [ite_eq_left rfl]
    split_ifs with h₂ h₃
    · have he : k=1 := by omega
      subst k
      exact dyadic_counts.1
    · have he : k=2 := by omega
      subst k
      exact dyadic_counts.2
    · apply Nat.eq_zero_of_not_pos
      rw [realPrimitiveCharCount_pos_iff, exists_real_primitive_prime_power_iff Nat.prime_two k]
      omega
  · by_cases h₁ : k+1=1
    · have hk : k=0 := by omega
      subst k
      simpa [h] using odd_prime_count hp h
    · simp only [ite_eq_right h, ite_eq_right h₁]
      apply Nat.eq_zero_of_not_pos
      rw [realPrimitiveCharCount_pos_iff, exists_real_primitive_prime_power_iff hp k]
      omega

private theorem exponent_pos {q : ℕ} [NeZero q] (p : q.primeFactors) : 0 < q.factorization p :=
  (Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd (NeZero.ne q)
    (Nat.dvd_of_mem_primeFactors p.property)

/-- A positive modulus admits a real primitive character exactly when every odd
prime factor occurs to exponent one and the dyadic exponent is zero, two, or three. -/
theorem exists_real_primitive_iff_prime_exponents (q : ℕ) [NeZero q] :
    (∃ χ : DirichletCharacter ℂ q, IsReal χ ∧ χ.IsPrimitive) ↔
      (q.factorization 2 = 0 ∨ q.factorization 2 = 2 ∨ q.factorization 2 = 3) ∧
      ∀ p ∈ q.primeFactors, p ≠ 2 → q.factorization p = 1 := by
  rw [← realPrimitiveCharCount_pos_iff, realPrimitiveCharCount_eq_prod_primePowers]
  have hlocal (p : q.primeFactors) := realPrimitiveCharCount_prime_power
    (Nat.prime_of_mem_primeFactors p.property) (exponent_pos p)
  have hpos : 0 < (∏ p : q.primeFactors, realPrimitiveCharCount ((p:ℕ)^q.factorization p)) ↔
      ∀ p : q.primeFactors, 0 < realPrimitiveCharCount ((p:ℕ)^q.factorization p) := by
    simp only [Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  rw [hpos]
  constructor
  · intro H
    constructor
    · by_cases h₂ : 2 ∈ q.primeFactors
      · let p : q.primeFactors := ⟨2,h₂⟩
        have hh := H p
        rw [hlocal p] at hh
        dsimp only [p] at hh
        split_ifs at hh <;> omega
      · exact Or.inl (Finsupp.notMem_support_iff.mp h₂)
    · intro p hp h₂
      have hh := H ⟨p,hp⟩
      rw [hlocal ⟨p,hp⟩, ite_eq_right h₂] at hh
      split_ifs at hh <;> omega
  · rintro ⟨h₂, ho⟩ p
    rw [hlocal p]
    by_cases he : (p:ℕ) = 2
    · rw [he]
      have hpos := exponent_pos p
      rw [he] at hpos
      rcases h₂ with hh | hh | hh <;> simp_all
    · simp [he,ho p p.property he]

/-- Given existence, there are two real primitive characters when the dyadic
exponent is three, and exactly one otherwise. -/
theorem realPrimitiveCharCount_of_exists (q : ℕ) [NeZero q]
    (H : ∃ χ : DirichletCharacter ℂ q, IsReal χ ∧ χ.IsPrimitive) :
    realPrimitiveCharCount q = if q.factorization 2 = 3 then 2 else 1 := by
  obtain ⟨h₂,ho⟩ := (exists_real_primitive_iff_prime_exponents q).mp H
  have hodd (p : q.primeFactors) (hn : (p:ℕ) ≠ 2) :
      realPrimitiveCharCount ((p:ℕ)^q.factorization p) = 1 := by
    rw [realPrimitiveCharCount_prime_power (Nat.prime_of_mem_primeFactors p.property) (exponent_pos p)]
    simp [hn,ho p p.property hn]
  rw [realPrimitiveCharCount_eq_prod_primePowers]
  by_cases hmem : 2 ∈ q.primeFactors
  · let t : q.primeFactors := ⟨2,hmem⟩
    rw [Finset.prod_eq_single_of_mem t (mem_univ _) (fun i _ hi => hodd i (fun he => hi (Subtype.ext he)))]
    rw [realPrimitiveCharCount_prime_power (Nat.prime_of_mem_primeFactors t.property) (exponent_pos t)]
    have ht : 0 < q.factorization 2 := exponent_pos t
    dsimp only [t]
    rcases h₂ with he | he | he <;> simp_all
  · have hz : q.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [ite_eq_right (by omega)]
    exact prod_eq_one fun i _ => hodd i (fun he => hmem (he ▸ i.property))

end AnalyticNumberTheory.DirichletLFunctions

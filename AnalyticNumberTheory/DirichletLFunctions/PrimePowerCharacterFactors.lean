import AnalyticNumberTheory.DirichletLFunctions.CoprimeCharacterFactors
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Prime-power components of Dirichlet characters

A character of positive modulus has one local factor at each exact prime power.
The inverse of the product equivalence recovers these local factors. Both the
values on integers and the conductor factor, including at the empty product.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {ι R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- The conductor of a finite product of characters at a common positive level is
the product of the conductors when they are pairwise coprime. -/
theorem conductor_finset_prod_of_pairwise [NeZero N] (χ : ι → DirichletCharacter R N)
    (hc : Pairwise fun i j => (χ i).conductor.Coprime (χ j).conductor) (s : Finset ι) :
    (∏ i ∈ s, χ i).conductor = ∏ i ∈ s, (χ i).conductor := by
  induction s using Finset.induction_on with
  | empty => simp [DirichletCharacter.conductor_one]
  | insert a s ha ih =>
    simp only [prod_insert ha]
    have hcop : (χ a).conductor.Coprime (∏ i ∈ s, (χ i).conductor) :=
      Nat.Coprime.prod_right fun i hi => hc (fun h => ha (h ▸ hi))
    rw [conductor_mul_of_coprime _ _ (ih.symm ▸ hcop), ih]

variable [Fintype ι]

/-- Lift a family of local characters to a common level and multiply them there. -/
def localCharacterProduct (q : ι → ℕ) (hd : ∀ i, q i ∣ N) :
    ((i : ι) → DirichletCharacter R (q i)) →* DirichletCharacter R N where
  toFun χ := ∏ i, (χ i).changeLevel (hd i)
  map_one' := by simp
  map_mul' χ ψ := by simp [prod_mul_distrib]

/-- The product of local characters over pairwise coprime levels has the product
of their conductors, even when the ambient level is a proper multiple. -/
theorem conductor_localCharacterProduct [NeZero N] (q : ι → ℕ) (hd : ∀ i, q i ∣ N)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (χ : (i : ι) → DirichletCharacter R (q i)) :
    (localCharacterProduct q hd χ).conductor = ∏ i, (χ i).conductor := by
  change (∏ i, (χ i).changeLevel (hd i)).conductor = _
  rw [conductor_finset_prod_of_pairwise]
  · simp only [DirichletCharacter.conductor_changeLevel]
  · intro i j hij
    simp only [DirichletCharacter.conductor_changeLevel]
    exact Nat.Coprime.of_dvd (χ i).conductor_dvd_level (χ j).conductor_dvd_level (hc hij)

/-- At the exact product of the levels, evaluation on any integer is the product
of the local evaluations. No coprimality of the integer or the levels is needed. -/
theorem localCharacterProduct_int [Nontrivial R] (q : ι → ℕ) (hd : ∀ i, q i ∣ N)
    (hN : N = ∏ i, q i) (χ : (i : ι) → DirichletCharacter R (q i)) (a : ℤ) :
    localCharacterProduct q hd χ a = ∏ i, χ i a := by
  by_cases ha : IsCoprime a (N:ℤ)
  · have hu : IsUnit (a : ZMod N) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr ha.symm
    let ev : DirichletCharacter R N →* R :=
      { toFun := fun ψ => ψ a, map_one' := MulChar.one_apply hu, map_mul' := fun _ _ => rfl }
    change ev (∏ i, (χ i).changeLevel (hd i)) = _
    rw [map_prod]
    exact prod_congr rfl fun i _ => DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha
  · rw [((localCharacterProduct q hd χ).apply_eq_zero_iff a).mpr ha]
    obtain ⟨i, hi⟩ : ∃ i, ¬ IsCoprime a (q i : ℤ) := by
      by_contra! h
      apply ha
      rw [hN, Nat.cast_prod]
      exact IsCoprime.prod_right fun i _ => h i
    exact (Finset.prod_eq_zero (mem_univ i) (((χ i).apply_eq_zero_iff a).mpr hi)).symm

/-- A character assembled at the exact product of pairwise coprime levels is
primitive if and only if each of its components is primitive. -/
theorem isPrimitive_localCharacterProduct_iff [NeZero N] (q : ι → ℕ) (hd : ∀ i, q i ∣ N)
    (hN : N = ∏ i, q i) (hc : Pairwise fun i j => (q i).Coprime (q j))
    (χ : (i : ι) → DirichletCharacter R (q i)) :
    (localCharacterProduct q hd χ).IsPrimitive ↔ ∀ i, (χ i).IsPrimitive := by
  let (i : ι) : NeZero (q i) := ⟨(Nat.pos_of_dvd_of_pos (hd i) (NeZero.pos N)).ne'⟩
  simp only [DirichletCharacter.isPrimitive_def, conductor_localCharacterProduct q hd hc, hN]
  constructor
  · intro he i
    have hle (j : ι) := Nat.le_of_dvd (NeZero.pos (q j)) (χ j).conductor_dvd_level
    by_contra hne
    have hlt := Finset.prod_lt_prod₀ (fun j (_ : j ∈ univ) => Nat.pos_of_ne_zero (χ j).conductor_ne_zero)
      (fun j _ => hle j) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) hne⟩
    exact hlt.ne he
  · intro h
    exact prod_congr rfl fun i _ => h i

/-- Character groups at pairwise coprime levels multiply bijectively onto
the character group of their product. -/
def localCharacterEquiv [NeZero N] (q : ι → ℕ) (hd : ∀ i, q i ∣ N)
    (hN : N = ∏ i, q i) (hc : Pairwise fun i j => (q i).Coprime (q j)) :
    ((i : ι) → DirichletCharacter ℂ (q i)) ≃* DirichletCharacter ℂ N := by
  letI (i : ι) : NeZero (q i) := ⟨(Nat.pos_of_dvd_of_pos (hd i) (NeZero.pos N)).ne'⟩
  apply MulEquiv.ofBijective (localCharacterProduct q hd)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro χ hχ
    have hprod := conductor_localCharacterProduct q hd hc χ
    rw [hχ, DirichletCharacter.conductor_one] at hprod
    funext i
    apply (conductor_eq_one_iff (χ i)).mp
    apply Nat.dvd_one.mp
    rw [hprod]
    exact dvd_prod_of_mem (fun j => (χ j).conductor) (mem_univ i)
  · simp only [Fintype.card_pi, card_dirichletCharacter_eq_totient]
    rw [hN]
    let φ : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
    have hm : φ.IsMultiplicative := ⟨Nat.totient_one, fun h => Nat.totient_mul h⟩
    exact (hm.map_prod q univ fun _ _ _ _ hij => hc hij).symm

private theorem primePower_dvd_level (p : N.primeFactors) :
    (p:ℕ) ^ N.factorization p ∣ N := Nat.ordProj_dvd N p

/-- The Chinese remainder decomposition of the complex character group of a positive
level into character groups of its exact prime-power factors. -/
def primePowerCharacterEquiv (N : ℕ) [NeZero N] :
    ((p : N.primeFactors) → DirichletCharacter ℂ ((p:ℕ) ^ N.factorization p)) ≃*
      DirichletCharacter ℂ N :=
  localCharacterEquiv _ primePower_dvd_level (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N))
    N.pairwise_coprime_pow_primeFactors_factorization

/-- The value of a character on any integer factors over its prime-power components. -/
theorem eq_prod_primePower_character_values [NeZero N] (χ : DirichletCharacter ℂ N) (a : ℤ) :
    χ a = ∏ p, ((primePowerCharacterEquiv N).symm χ p) a := by
  let E := primePowerCharacterEquiv N
  have h := localCharacterProduct_int _ primePower_dvd_level
    (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N)) (E.symm χ) a
  change E (E.symm χ) a = _ at h
  simpa only [E.apply_symm_apply] using h

/-- The exact factorization of the conductor over prime-power components. -/
theorem conductor_eq_prod_primePower_conductors [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.conductor = ∏ p, ((primePowerCharacterEquiv N).symm χ p).conductor := by
  let E := primePowerCharacterEquiv N
  have h := conductor_localCharacterProduct _ primePower_dvd_level
    N.pairwise_coprime_pow_primeFactors_factorization (E.symm χ)
  change (E (E.symm χ)).conductor = _ at h
  simpa only [E.apply_symm_apply] using h

/-- A complex character of positive level is primitive exactly when all of its
prime-power components are primitive. -/
theorem isPrimitive_iff_primePower_components [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.IsPrimitive ↔ ∀ p, ((primePowerCharacterEquiv N).symm χ p).IsPrimitive := by
  let E := primePowerCharacterEquiv N
  have h := isPrimitive_localCharacterProduct_iff _ primePower_dvd_level
    (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N))
    N.pairwise_coprime_pow_primeFactors_factorization (E.symm χ)
  change (E (E.symm χ)).IsPrimitive ↔ _ at h
  simpa only [E.apply_symm_apply] using h

end AnalyticNumberTheory.DirichletLFunctions

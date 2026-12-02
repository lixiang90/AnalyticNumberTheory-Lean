import AnalyticNumberTheory.DirichletLFunctions.CharacterPeriods
import AnalyticNumberTheory.DirichletLFunctions.RealPrimitiveConductors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! # Jacobi symbols as Dirichlet characters

For an odd positive denominator q = r²d with d squarefree, the Jacobi
character is induced by the primitive Jacobi character of level d. Its least
period on the integers is the product of the distinct prime divisors of q.
-/

noncomputable section

open Finset UniqueFactorizationMonoid
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

private def jacobiValue (q : ℕ) (x : ZMod q) : ℂ := jacobiSym (x.val : ℤ) q

private theorem jacobiValue_int (q : ℕ) [NeZero q] (a : ℤ) :
    jacobiValue q a = (jacobiSym a q : ℂ) := by
  apply congrArg (fun j : ℤ => (j : ℂ))
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ q).mp
  simp

/-- The Jacobi symbol of positive denominator q as a complex Dirichlet character. -/
def jacobiCharacter (q : ℕ) [NeZero q] : DirichletCharacter ℂ q where
  toFun := jacobiValue q
  map_one' := by simpa only [Int.cast_one, jacobiSym.one_left] using jacobiValue_int q 1
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    rw [← Int.cast_mul, jacobiValue_int, jacobiValue_int, jacobiValue_int, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' x hx := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [jacobiValue_int]
    have h : a.gcd q ≠ 1 := fun hg => hx
      ((ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (Int.isCoprime_iff_gcd_eq_one.mpr hg).symm)
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr h, Int.cast_zero]

/-- The character agrees with the integer-valued Jacobi symbol at every integer. -/
theorem jacobiCharacter_int (q : ℕ) [NeZero q] (a : ℤ) :
    jacobiCharacter q a = (jacobiSym a q : ℂ) := jacobiValue_int q a

/-- The Jacobi character is real at every positive level. -/
theorem jacobiCharacter_isReal (q : ℕ) [NeZero q] : IsReal (jacobiCharacter q) := by
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp [jacobiCharacter_int]

/-- At prime level the Jacobi character is the Legendre character. -/
theorem jacobiCharacter_prime (p : ℕ) [Fact p.Prime] : jacobiCharacter p = legendreCharacter p := by
  apply MulChar.ext'
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [jacobiCharacter_int, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

private theorem jacobiSym_prod {ι : Type*} (s : Finset ι) (v : ι → ℕ) (hn : ∀ i, v i ≠ 0) (a : ℤ) :
    jacobiSym a (∏ i ∈ s, v i) = ∏ i ∈ s, jacobiSym a (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, jacobiSym.mul_right' a (hn i) (prod_ne_zero_iff.mpr fun j _ => hn j), ih]

/-- For an odd squarefree denominator, the Jacobi character is the product of
primitive Legendre characters at distinct primes and is primitive. -/
theorem jacobiCharacter_isPrimitive_of_odd_squarefree (ho : Odd q) (hs : Squarefree q) :
    (jacobiCharacter q).IsPrimitive := by
  let v (p : q.primeFactors) : ℕ := p
  let (p : q.primeFactors) : Fact (v p).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hd (p : q.primeFactors) : v p ∣ q := Nat.dvd_of_mem_primeFactors p.property
  have hq : q = ∏ p, v p := (Finset.prod_coe_sort q.primeFactors id |>.trans
    (Nat.prod_primeFactors_of_squarefree hs)).symm
  have hc : Pairwise fun p r => (v p).Coprime (v r) := fun p r h =>
    (Nat.coprime_primes (Fact.out : (v p).Prime) (Fact.out : (v r).Prime)).mpr fun he => h (Subtype.ext he)
  have he : jacobiCharacter q = localCharacterProduct v hd (fun p => jacobiCharacter (v p)) := by
    apply MulChar.ext'
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [localCharacterProduct_int v hd hq, jacobiCharacter_int]
    simp_rw [jacobiCharacter_int]
    conv_lhs => rw [hq]
    rw [jacobiSym_prod _ v (fun p => (Fact.out : (v p).Prime).ne_zero), Int.cast_prod]
  rw [he, isPrimitive_localCharacterProduct_iff v hd hq hc]
  intro p
  rw [jacobiCharacter_prime]
  exact (legendreCharacter_real_primitive (ho.ne_two_of_dvd_nat (hd p))).2

/-- A square in the denominator may be removed when inducing the character.
The change of level restores all zeros at primes dividing the square. -/
theorem jacobiCharacter_eq_changeLevel_of_sq_mul {r d : ℕ} [NeZero d] (he : r ^ 2 * d = q) :
    jacobiCharacter q = (jacobiCharacter d).changeLevel (he ▸ Nat.dvd_mul_left d (r ^ 2)) := by
  apply MulChar.ext
  intro u
  let a : ℤ := (u : ZMod q).val
  have hu : (a : ZMod q) = u := by simp [a]
  have hc : IsCoprime a (q : ℤ) := ((ZMod.isUnit_intCast_iff_isCoprime a q).mp (hu ▸ u.isUnit)).symm
  have hrq : r ∣ q := he ▸ (dvd_pow_self r (by decide : 2 ≠ 0)).trans (Nat.dvd_mul_right _ _)
  have hr : r ≠ 0 := fun h => NeZero.ne q (by simpa [h] using he.symm)
  have hsq := jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp
    (hc.of_isCoprime_of_dvd_right (show (r : ℤ) ∣ (q : ℤ) by exact_mod_cast hrq)))
  have hj : jacobiSym a q = jacobiSym a d := by
    rw [← he, jacobiSym.mul_right' a (pow_ne_zero 2 hr) (NeZero.ne d), jacobiSym.pow_right, hsq, one_mul]
  rw [← hu, jacobiCharacter_int, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc,
    jacobiCharacter_int, hj]

/-- If q = r²d is odd with d squarefree, d is exactly the conductor. -/
theorem conductor_jacobiCharacter_of_sq_mul {r d : ℕ} [NeZero d] (ho : Odd q)
    (he : r ^ 2 * d = q) (hs : Squarefree d) : (jacobiCharacter q).conductor = d := by
  have hd : d ∣ q := he ▸ Nat.dvd_mul_left d (r ^ 2)
  rw [jacobiCharacter_eq_changeLevel_of_sq_mul he, DirichletCharacter.conductor_changeLevel]
  exact jacobiCharacter_isPrimitive_of_odd_squarefree (ho.of_dvd_nat hd) hs

/-- Every integer value of the inducing primitive character is the Jacobi
symbol with the squarefree part of the denominator. -/
theorem primitiveCharacter_jacobiCharacter_int {r d : ℕ} [NeZero d] (ho : Odd q)
    (he : r ^ 2 * d = q) (hs : Squarefree d) (a : ℤ) :
    (jacobiCharacter q).primitiveCharacter a = (jacobiSym a d : ℂ) := by
  have hd : d ∣ q := he ▸ Nat.dvd_mul_left d (r ^ 2)
  rw [jacobiCharacter_eq_changeLevel_of_sq_mul he, DirichletCharacter.primitiveCharacter_changeLevel_apply]
  by_cases ha : IsCoprime a (d : ℤ)
  · rw [DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ ha, jacobiCharacter_int]
  · have hc : (jacobiCharacter d).conductor = d := jacobiCharacter_isPrimitive_of_odd_squarefree (ho.of_dvd_nat hd) hs
    rw [((jacobiCharacter d).primitiveCharacter.apply_eq_zero_iff a).mpr (by rwa [hc]),
      jacobiSym.eq_zero_iff_not_coprime.mpr (fun h => ha (Int.isCoprime_iff_gcd_eq_one.mpr h)), Int.cast_zero]

/-- The Jacobi character of an odd denominator is primitive exactly for squarefree denominators. -/
theorem jacobiCharacter_isPrimitive_iff (ho : Odd q) : (jacobiCharacter q).IsPrimitive ↔ Squarefree q := by
  refine ⟨fun hp => ?_, jacobiCharacter_isPrimitive_of_odd_squarefree ho⟩
  obtain ⟨r, d, he, hs⟩ := exists_sq_mul_squarefree q
  let : NeZero d := ⟨hs.ne_zero⟩
  have hc := conductor_jacobiCharacter_of_sq_mul ho he hs
  rw [DirichletCharacter.isPrimitive_def] at hp
  exact (hc.symm.trans hp) ▸ hs

/-- At odd level the real primitive characters are precisely the Jacobi characters
with squarefree denominator. -/
theorem real_primitive_odd_iff_jacobiCharacter (ho : Odd q) (χ : DirichletCharacter ℂ q) :
    IsReal χ ∧ χ.IsPrimitive ↔ Squarefree q ∧ χ = jacobiCharacter q := by
  constructor
  · intro h
    have H : ∃ ψ : DirichletCharacter ℂ q, IsReal ψ ∧ ψ.IsPrimitive := ⟨χ, h⟩
    have hexp := ((exists_real_primitive_iff_prime_exponents q).mp H).2
    have hs : Squarefree q := by
      apply Nat.squarefree_of_factorization_le_one (NeZero.ne q)
      intro p
      by_cases hp : p ∈ q.primeFactors
      · exact (hexp p hp (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))).le
      · rw [Finsupp.notMem_support_iff.mp hp]
        decide
    have hcard : Fintype.card (RealPrimitiveCharacter q) = 1 := by
      calc
        _ = realPrimitiveCharCount q := by unfold realPrimitiveCharCount; congr!
        _ = 1 := by simp [realPrimitiveCharCount_of_exists q H, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat]
    let : Subsingleton (RealPrimitiveCharacter q) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨hs, congrArg Subtype.val (Subsingleton.elim (⟨χ, h⟩ : RealPrimitiveCharacter q)
      ⟨jacobiCharacter q, jacobiCharacter_isReal q, jacobiCharacter_isPrimitive_of_odd_squarefree ho hs⟩)⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨jacobiCharacter_isReal q, jacobiCharacter_isPrimitive_of_odd_squarefree ho hs⟩

/-- The Jacobi symbol has least positive period equal to the radical of its odd denominator. -/
theorem jacobiCharacter_least_period (ho : Odd q) :
    IsLeast {T : ℕ | 0 < T ∧ Function.Periodic (fun a : ℤ => jacobiSym a q) (T : ℤ)} (radical q) := by
  obtain ⟨r, d, he, hs⟩ := exists_sq_mul_squarefree q
  let : NeZero d := ⟨hs.ne_zero⟩
  have hd : d ∣ q := he ▸ Nat.dvd_mul_left d (r ^ 2)
  have hdr : d ∣ radical q := by
    have h := radical_dvd_radical hd (NeZero.ne q)
    rwa [Nat.radical_eq_prod_primeFactors (n := d), Nat.prod_primeFactors_of_squarefree hs] at h
  have hperiod (T : ℕ) : Function.Periodic (fun a : ℤ => jacobiCharacter q a) (T : ℤ) ↔
      Function.Periodic (fun a : ℤ => jacobiSym a q) (T : ℤ) := by
    simp only [Function.Periodic, jacobiCharacter_int, Int.cast_inj]
  have h := isLeast_character_period (jacobiCharacter q)
  simpa only [characterPeriod, conductor_jacobiCharacter_of_sq_mul ho he hs, Nat.lcm_eq_right hdr,
    Set.mem_ofPred_eq, hperiod, IsLeast, mem_lowerBounds] using h

end AnalyticNumberTheory.DirichletLFunctions

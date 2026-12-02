import AnalyticNumberTheory.DirichletLFunctions.PrimePowerCharacterFactors
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Radical.NatInt

/-! # The least period of a Dirichlet character

For the extension of a Dirichlet character to all integers, its conductor
controls its values on units and the radical of its level controls its zeros.
The least positive period is the least common multiple of these two numbers.
-/

noncomputable section

open UniqueFactorizationMonoid

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem char_period_level (χ : DirichletCharacter ℂ q) :
    Function.Periodic (fun a : ℤ => χ a) (q : ℤ) := by
  intro a
  simp

private theorem eq_of_period_of_modEq {F : ℤ → ℂ} {d : ℕ} (h : Function.Periodic F (d : ℤ))
    {x y : ℤ} (hxy : x ≡ y [ZMOD (d : ℤ)]) : F x = F y := by
  obtain ⟨k, hk⟩ := hxy.dvd
  have he : y = x + k * (d : ℤ) := by rw [mul_comm]; omega
  rw [he]
  simpa only [Int.cast_id] using (h.int_mul k x).symm

/-- A period which divides the level allows the character to descend to that divisor. -/
theorem factorsThrough_of_character_period {d : ℕ} (χ : DirichletCharacter ℂ q) (hd : d ∣ q)
    (h : Function.Periodic (fun a : ℤ => χ a) (d : ℤ)) : χ.FactorsThrough d := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro u hu
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  have huv := congrArg Units.val (MonoidHom.mem_ker.mp hu)
  have hred : (((u : ZMod q).val : ℕ) : ZMod d) = 1 := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hd]
    exact huv
  have hmod : ((u : ZMod q).val : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_natCast, Int.cast_one] using hred
  simpa only [MulChar.coe_toUnitHom, Units.val_one, Int.cast_natCast, ZMod.natCast_zmod_val,
    Int.cast_one, map_one] using eq_of_period_of_modEq h hmod

/-- Every additive period of the character on the integers is divisible by its conductor. -/
theorem conductor_dvd_character_period (χ : DirichletCharacter ℂ q) {T : ℕ}
    (h : Function.Periodic (fun a : ℤ => χ a) (T : ℤ)) : χ.conductor ∣ T := by
  have hg : Function.Periodic (fun a : ℤ => χ a) (q.gcd T : ℤ) := by
    rw [Nat.gcd_eq_gcd_ab]
    simpa only [Int.cast_id, mul_comm (Nat.gcdA q T), mul_comm (Nat.gcdB q T)] using
      ((char_period_level χ).int_mul (Nat.gcdA q T)).add_period (h.int_mul (Nat.gcdB q T))
  exact (χ.conductor_dvd_of_mem_conductorSet
    (factorsThrough_of_character_period χ (Nat.gcd_dvd_left q T) hg)).trans (Nat.gcd_dvd_right q T)

omit [NeZero q] in
/-- Every prime divisor of the level divides every period of the character on the integers. -/
theorem radical_dvd_character_period (χ : DirichletCharacter ℂ q) {T : ℕ}
    (h : Function.Periodic (fun a : ℤ => χ a) (T : ℤ)) : radical q ∣ T := by
  by_cases hT : T = 0
  · simp [hT]
  apply (Nat.radical_dvd_iff hT).mpr
  intro p hp
  obtain ⟨hprime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hT⟩
  by_contra hnd
  obtain ⟨u, v, huv⟩ := (hprime.coprime_iff_not_dvd.mpr hnd).isCoprime
  have hz : χ (p : ZMod q) = 0 := (char_nat_eq_zero_iff_not_coprime χ p).mpr
    (fun hc => hprime.coprime_iff_not_dvd.mp hc hpq)
  have he := h.int_mul v (u * (p : ℤ))
  change χ ((u * (p : ℤ) + v * (T : ℤ) : ℤ) : ZMod q) = χ ((u * (p : ℤ) : ℤ) : ZMod q) at he
  simp [huv, Int.cast_mul, hz] at he

private theorem isCoprime_radical_iff (a : ℤ) :
    IsCoprime a (radical q : ℕ) ↔ IsCoprime a (q : ℤ) := by
  constructor
  · intro h
    apply h.pow_right.of_isCoprime_of_dvd_right (y := ((radical q : ℕ) : ℤ) ^ q)
    exact_mod_cast Nat.dvd_radical_pow_self (NeZero.ne q)
  · intro h
    apply h.of_isCoprime_of_dvd_right
    exact_mod_cast (radical_dvd_self : radical q ∣ q)

/-- The principal character of level q has the radical of q as a period. -/
theorem principalChar_period_radical (q : ℕ) [NeZero q] :
    Function.Periodic (fun a : ℤ => principalChar q a) ((radical q : ℕ) : ℤ) := by
  intro a
  change principalChar q ((a + ((radical q : ℕ) : ℤ) : ℤ) : ZMod q) = principalChar q a
  have hshift : IsCoprime (a + ((radical q : ℕ) : ℤ)) q ↔ IsCoprime a q := by
    rw [← isCoprime_radical_iff (q := q) (a + _), ← isCoprime_radical_iff (q := q) a]
    simpa only [mul_one] using (IsCoprime.add_mul_left_left_iff (x := a)
      (y := ((radical q : ℕ) : ℤ)) (z := 1))
  simp only [principalChar_apply_int, hshift]

/-- A natural shift is a period exactly when it is a multiple of both the conductor
and the radical of the level. This includes the zero shift and modulus one. -/
theorem character_period_iff (χ : DirichletCharacter ℂ q) (T : ℕ) :
    Function.Periodic (fun a : ℤ => χ a) (T : ℤ) ↔ χ.conductor ∣ T ∧ radical q ∣ T := by
  constructor
  · exact fun h => ⟨conductor_dvd_character_period χ h, radical_dvd_character_period χ h⟩
  · rintro ⟨hf, hr⟩
    have hprincipal : Function.Periodic (fun a : ℤ => principalChar q a) (T : ℤ) := by
      obtain ⟨k, rfl⟩ := hr
      simpa only [Nat.cast_mul, mul_comm (k : ℤ)] using (principalChar_period_radical q).nat_mul k
    have hprimitive : Function.Periodic (fun a : ℤ => χ.primitiveCharacter a) (T : ℤ) := by
      intro a
      change χ.primitiveCharacter ((a + (T : ℤ) : ℤ) : ZMod χ.conductor) = _
      rw [Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hf, add_zero]
    intro a
    change χ ((a + (T : ℤ) : ℤ) : ZMod q) = χ (a : ZMod q)
    rw [induced_factorization_int χ, induced_factorization_int χ]
    exact congrArg₂ (· * ·) (hprincipal a) (hprimitive a)

/-- The least common multiple of the conductor and the product of the distinct primes
dividing the level. This is the least period of the character on all integers. -/
def characterPeriod {N : ℕ} (χ : DirichletCharacter ℂ N) : ℕ :=
  χ.conductor.lcm (radical N)

/-- The least positive period of the extension to the integers. -/
theorem isLeast_character_period (χ : DirichletCharacter ℂ q) :
    IsLeast {T : ℕ | 0 < T ∧ Function.Periodic (fun a : ℤ => χ a) (T : ℤ)}
      (characterPeriod χ) := by
  constructor
  · exact ⟨Nat.lcm_pos (conductor_pos χ) (Nat.radical_pos _),
      (character_period_iff χ _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩⟩
  · intro T hT
    obtain ⟨hf, hr⟩ := (character_period_iff χ T).mp hT.2
    exact Nat.le_of_dvd hT.1 (Nat.lcm_dvd hf hr)

/-- At squarefree level every character has least period equal to its level. -/
theorem isLeast_character_period_of_squarefree (χ : DirichletCharacter ℂ q) (hq : Squarefree q) :
    IsLeast {T : ℕ | 0 < T ∧ Function.Periodic (fun a : ℤ => χ a) (T : ℤ)} q := by
  simpa only [characterPeriod, Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hq,
    Nat.lcm_eq_right χ.conductor_dvd_level] using isLeast_character_period χ

omit [NeZero q] in
/-- The least period divides the level, including for imprimitive characters. -/
theorem characterPeriod_dvd_level (χ : DirichletCharacter ℂ q) : characterPeriod χ ∣ q :=
  Nat.lcm_dvd χ.conductor_dvd_level radical_dvd_self

/-- Over a product of pairwise coprime levels the least period is the product
of the least periods of all local characters. -/
theorem characterPeriod_localCharacterProduct {ι : Type*} [Fintype ι] (levels : ι → ℕ)
    (hd : ∀ i, levels i ∣ q) (hq : q = ∏ i, levels i)
    (hc : Pairwise fun i j => (levels i).Coprime (levels j))
    (χ : (i : ι) → DirichletCharacter ℂ (levels i)) :
    characterPeriod (localCharacterProduct levels hd χ) = ∏ i, characterPeriod (χ i) := by
  have hr : radical q = ∏ i, radical (levels i) := by
    rw [hq]
    exact radical_prod Finset.univ fun _ _ _ _ hij => Nat.coprime_iff_isRelPrime.mp (hc hij)
  change Nat.lcm (localCharacterProduct levels hd χ).conductor (radical q) = _
  rw [conductor_localCharacterProduct levels hd hc, hr]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_left _ _)
      (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_right _ _)
  · apply Fintype.prod_dvd_of_isRelPrime
    · intro i j hij
      exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.of_dvd (characterPeriod_dvd_level (χ i))
        (characterPeriod_dvd_level (χ j)) (hc hij))
    · intro i
      exact Nat.lcm_dvd
        ((Finset.dvd_prod_of_mem (fun j => (χ j).conductor) (Finset.mem_univ i)).trans (Nat.dvd_lcm_left _ _))
        ((Finset.dvd_prod_of_mem (fun j => radical (levels j)) (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))

/-- The least period factors into the least periods of the canonical prime-power components. -/
theorem characterPeriod_eq_prod_primePower (χ : DirichletCharacter ℂ q) :
    characterPeriod χ = ∏ p, characterPeriod ((primePowerCharacterEquiv q).symm χ p) := by
  let E := primePowerCharacterEquiv q
  have h := characterPeriod_localCharacterProduct _ (fun p : q.primeFactors => Nat.ordProj_dvd q p)
    (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q))
    q.pairwise_coprime_pow_primeFactors_factorization (E.symm χ)
  change characterPeriod (E (E.symm χ)) = _ at h
  simpa only [E.apply_symm_apply] using h

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Congruence tests for the conductor

On integers coprime to its level a character depends only on residues modulo
d precisely when its conductor divides d, even if d does not divide the level.
The generalized Chinese remainder theorem reduces the converse to the kernel
of reduction modulo gcd(q,d).
-/

noncomputable section

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- On integers coprime to the level, a multiple of the conductor determines the value. -/
theorem character_eq_of_unit_modEq (χ : DirichletCharacter ℂ q) {d : ℕ} (hd : χ.conductor ∣ d)
    {a b : ℤ} (ha : IsCoprime a (q : ℤ)) (hb : IsCoprime b (q : ℤ))
    (hab : a ≡ b [ZMOD (d : ℤ)]) : χ a = χ b := by
  rw [← χ.primitiveCharacter_apply_of_isCoprime ha, ← χ.primitiveCharacter_apply_of_isCoprime hb]
  exact congrArg χ.primitiveCharacter ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (hab.of_dvd (Int.natCast_dvd_natCast.mpr hd)))

/-- A natural d is a multiple of the conductor iff every unit integer congruent
to 1 modulo d has character value 1. No divisibility relation d ∣ q is required. -/
theorem conductor_dvd_iff_one_on_congruent_units (χ : DirichletCharacter ℂ q) (d : ℕ) :
    χ.conductor ∣ d ↔ ∀ a : ℤ, IsCoprime a (q : ℤ) → a ≡ 1 [ZMOD (d : ℤ)] → χ a = 1 := by
  constructor
  · intro hd a ha h
    simpa only [Int.cast_one, map_one] using character_eq_of_unit_modEq χ hd ha isCoprime_one_left h
  · intro H
    let g := q.gcd d
    have hg : g ∣ q := Nat.gcd_dvd_left q d
    have hf : χ.FactorsThrough g := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hg]
      intro u hu
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      have hred : (((u : ZMod q).val : ℕ) : ZMod g) = 1 := by
        rw [ZMod.natCast_val, ← ZMod.unitsMap_val hg]
        exact congrArg Units.val (MonoidHom.mem_ker.mp hu)
      have hcompat : (u : ZMod q).val ≡ 1 [MOD q.gcd d] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa only [Nat.cast_one] using hred
      obtain ⟨k, hkq, hkd⟩ := Nat.chineseRemainder' hcompat
      have hku : (k : ZMod q) = u := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hkq).trans (ZMod.natCast_zmod_val (u : ZMod q))
      have hcop : k.Coprime q := (ZMod.isUnit_iff_coprime k q).mp (hku ▸ u.isUnit)
      have hk1 : (k : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by
        simpa only [Nat.cast_one] using (Int.natCast_modEq_iff.mpr hkd)
      simpa only [Int.cast_natCast, hku, MulChar.coe_toUnitHom, Units.val_one] using H k hcop.isCoprime hk1
    exact (χ.conductor_dvd_of_mem_conductorSet hf).trans (Nat.gcd_dvd_right q d)

/-- Congruence modulo d determines all character values on units iff the conductor divides d. -/
theorem conductor_dvd_iff_congruent_units (χ : DirichletCharacter ℂ q) (d : ℕ) :
    χ.conductor ∣ d ↔ ∀ a b : ℤ, IsCoprime a (q : ℤ) → IsCoprime b (q : ℤ) →
      a ≡ b [ZMOD (d : ℤ)] → χ a = χ b := by
  refine ⟨fun hd _ _ => character_eq_of_unit_modEq χ hd, ?_⟩
  intro H
  apply (conductor_dvd_iff_one_on_congruent_units χ d).mpr
  intro a ha h
  simpa only [Int.cast_one, map_one] using H a 1 ha isCoprime_one_left h

/-- At a divisor of the level, descent is equivalent to the single congruence-to-one test. -/
theorem factorsThrough_iff_one_on_congruent_units (χ : DirichletCharacter ℂ q) {d : ℕ} (hd : d ∣ q) :
    χ.FactorsThrough d ↔ ∀ a : ℤ, IsCoprime a (q : ℤ) → a ≡ 1 [ZMOD (d : ℤ)] → χ a = 1 :=
  (χ.mem_conductorSet_iff_conductor_dvd hd).trans (conductor_dvd_iff_one_on_congruent_units χ d)

/-- Imprimitivity is equivalent to agreement on units in equal classes of some
smaller positive modulus, even when that modulus is not assumed to divide q. -/
theorem not_isPrimitive_iff_smaller_unit_modulus (χ : DirichletCharacter ℂ q) :
    ¬ χ.IsPrimitive ↔ ∃ d : ℕ, 0 < d ∧ d < q ∧
      ∀ a b : ℤ, IsCoprime a (q : ℤ) → IsCoprime b (q : ℤ) → a ≡ b [ZMOD (d : ℤ)] → χ a = χ b := by
  constructor
  · intro h
    exact ⟨χ.conductor, conductor_pos χ, lt_of_le_of_ne
      (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level) h,
      (conductor_dvd_iff_congruent_units χ _).mp dvd_rfl⟩
  · rintro ⟨d, hd, hlt, h⟩ hp
    have hh := (conductor_dvd_iff_congruent_units χ d).mpr h
    rw [(DirichletCharacter.isPrimitive_def _).mp hp] at hh
    exact hlt.not_ge (Nat.le_of_dvd hd hh)

/-- Primitivity can be tested just below the level: for every prime p dividing q
some unit integer is 1 modulo q/p but has nontrivial character value. -/
theorem isPrimitive_iff_exists_nontrivial_on_prime_quotients (χ : DirichletCharacter ℂ q) :
    χ.IsPrimitive ↔ ∀ p : ℕ, p.Prime → p ∣ q → ∃ a : ℤ, IsCoprime a (q : ℤ) ∧
      a ≡ 1 [ZMOD ((q / p : ℕ) : ℤ)] ∧ χ a ≠ 1 := by
  constructor
  · intro h p hp hd
    by_contra! hall
    have hf := (conductor_dvd_iff_one_on_congruent_units χ (q / p)).mpr hall
    rw [(DirichletCharacter.isPrimitive_def _).mp h] at hf
    exact (Nat.div_lt_self (NeZero.pos q) hp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hp.pos) hf)
  · intro H
    by_contra hn
    let f := χ.conductor
    obtain ⟨k, hk⟩ := χ.conductor_dvd_level
    have hk1 : k ≠ 1 := by
      intro he
      apply hn
      change χ.conductor = q
      simpa [he] using hk.symm
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hk1
    have he : q = (f * t) * p := hk.trans (by rw [ht]; change f * (p * t) = f * t * p; ring)
    have hd : p ∣ q := he.symm ▸ Nat.dvd_mul_left p (f * t)
    have hquot : q / p = f * t := (congrArg (fun n : ℕ => n / p) he).trans (Nat.mul_div_cancel _ hp.pos)
    have hf : f ∣ q / p := hquot.symm ▸ Nat.dvd_mul_right f t
    obtain ⟨a, ha, hcon, hv⟩ := H p hp hd
    exact hv ((conductor_dvd_iff_one_on_congruent_units χ _).mp hf a ha hcon)

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.PrimePowerPrimitivity
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Real primitive characters of prime-power level

At an odd prime the Legendre character is the only real primitive character.
Above an odd prime square the last relative kernel has odd order, while at
a power of two at least sixteen its generator is a square. The two exceptional
dyadic levels have explicit characters of moduli four and eight.
-/

noncomputable section

open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p q : ℕ}

/-- Embedding an integer-valued Dirichlet character into the complex numbers
gives a real character. -/
theorem isReal_intCast_character (χ : DirichletCharacter ℤ q) :
    IsReal (χ.ringHomComp (Int.castRingHom ℂ)) := by
  intro a
  simp [MulChar.ringHomComp_apply]

/-- The Legendre symbol as a complex Dirichlet character of prime level. -/
def legendreCharacter (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The Legendre character is real and primitive at every odd prime. -/
theorem legendreCharacter_real_primitive [Fact p.Prime] (hp₂ : p ≠ 2) :
    IsReal (legendreCharacter p) ∧ (legendreCharacter p).IsPrimitive := by
  refine ⟨isReal_intCast_character _, (isPrimitive_prime_iff_ne_one Fact.out _).mpr ?_⟩
  change (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1
  rw [ne_eq, MulChar.ringHomComp_eq_one_iff (Int.cast_injective (α := ℂ))]
  exact quadraticChar_ne_one (by simpa only [ZMod.ringChar_zmod_n] using hp₂)

/-- On a cyclic unit group there is at most one real nonprincipal character. -/
theorem eq_of_isReal_nonprincipal_of_cyclic [IsCyclic (ZMod q)ˣ] {χ ψ : DirichletCharacter ℂ q}
    (hχ : IsReal χ) (hψ : IsReal ψ) (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1) : χ = ψ := by
  obtain ⟨g,hgen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hinj : Function.Injective (fun ξ : DirichletCharacter ℂ q => ξ (g:ZMod q)) := by
    intro ξ η he
    have hg : ξ.toUnitHom g = η.toUnitHom g := Units.ext (by simpa only [MulChar.coe_toUnitHom] using he)
    apply MulChar.ext_iff.mpr
    intro u
    obtain ⟨k,hk⟩ := hgen u
    rw [← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom, ← hk, map_zpow, map_zpow, hg]
  have hsign (ξ : DirichletCharacter ℂ q) (hr : IsReal ξ) (hn : ξ ≠ 1) : ξ (g:ZMod q) = -1 := by
    rcases (isReal_iff_apply_mem ξ).mp hr g with hz | ho | hm
    · exact ((g.isUnit.map ξ).ne_zero hz).elim
    · exact (hn (hinj (ho.trans (MulChar.one_apply_coe g).symm))).elim
    · exact hm
  exact hinj ((hsign χ hχ hnχ).trans (hsign ψ hψ hnψ).symm)

/-- The Legendre character is the unique real primitive complex character at an odd prime. -/
theorem real_primitive_prime_iff_legendre [Fact p.Prime] (h₂ : p ≠ 2) (χ : DirichletCharacter ℂ p) :
    IsReal χ ∧ χ.IsPrimitive ↔ χ = legendreCharacter p := by
  obtain ⟨hr,hp⟩ := legendreCharacter_real_primitive h₂
  constructor
  · rintro ⟨hχ,hprim⟩
    apply eq_of_isReal_nonprincipal_of_cyclic hχ hr
    · exact (isPrimitive_prime_iff_ne_one Fact.out _).mp hprim
    · exact (isPrimitive_prime_iff_ne_one Fact.out _).mp hp
  · rintro rfl
    exact ⟨hr,hp⟩

/-- No real character modulo p^(k+2) is primitive when p is odd. -/
theorem not_isPrimitive_odd_prime_pow_of_isReal (hp : p.Prime) (h₂ : p ≠ 2)
    (k : ℕ) {χ : DirichletCharacter ℂ (p^(k+2))} (hr : IsReal χ) : ¬ χ.IsPrimitive := by
  let d := p^(k+1)
  let g := 1+(d : ZMod (p^(k+2)))
  have hs : p^(k+2) ∣ d^2 := by
    dsimp only [d]
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hg : g^p = 1 := by
    change (1+(d : ZMod (p^(k+2))))^p = 1
    rw [one_add_pow_mod_of_dvd_sq hs, ← Nat.cast_mul]
    have hmul : p*d = p^(k+2) := (pow_succ' p (k+1)).symm
    rw [hmul, ZMod.natCast_self, add_zero]
  have hval : (χ g)^p = 1 := by rw [← map_pow, hg, map_one]
  intro hprim
  have hne := (isPrimitive_prime_pow_iff_one_add_ne_one hp k χ).mp hprim
  rcases (isReal_iff_apply_mem χ).mp hr g with hz | ho | hm
  · rw [hz, zero_pow hp.ne_zero] at hval
    exact zero_ne_one hval
  · exact hne ho
  · rw [hm, (hp.odd_of_ne_two h₂).neg_one_pow] at hval
    norm_num at hval

/-- No real character modulo 2^(k+4) is primitive. The last relative unit is
the square of 1+2^(k+2). -/
theorem not_isPrimitive_two_pow_of_isReal (k : ℕ) {χ : DirichletCharacter ℂ (2^(k+4))}
    (hr : IsReal χ) : ¬ χ.IsPrimitive := by
  let d := 2^(k+2)
  let z := 1+(d : ZMod (2^(k+4)))
  have hs : 2^(k+4) ∣ d^2 := by
    dsimp only [d]
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hz : z^2 = 1+((2^(k+3):ℕ):ZMod (2^(k+4))) := by
    change (1+(d : ZMod (2^(k+4))))^2 = _
    rw [one_add_pow_mod_of_dvd_sq hs, show (2^(k+3):ℕ) = 2*d from pow_succ' 2 (k+2)]
    push_cast
    rfl
  have hu : IsUnit z := by
    apply IsNilpotent.isUnit_one_add
    exact ⟨2, by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hs⟩
  have hχ := (isReal_iff_sq_eq_one χ).mp hr
  intro hp
  apply (isPrimitive_prime_pow_iff_one_add_ne_one Nat.prime_two (k+2) χ).mp hp
  rw [← hz, map_pow, ← MulChar.pow_apply' χ (by decide : 2 ≠ 0), hχ, MulChar.one_apply hu]

/-- The classical character χ₄ modulo four and both characters χ₈, χ₈' modulo
eight are primitive after extending their integer values to the complex numbers. -/
theorem dyadic_quadratic_characters_primitive :
    DirichletCharacter.IsPrimitive (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ∧
    DirichletCharacter.IsPrimitive (ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)) ∧
    DirichletCharacter.IsPrimitive (ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)) := by
  refine ⟨(isPrimitive_prime_pow_iff_one_add_ne_one Nat.prime_two 0 _).mpr ?_,
    (isPrimitive_prime_pow_iff_one_add_ne_one Nat.prime_two 1 _).mpr ?_,
    (isPrimitive_prime_pow_iff_one_add_ne_one Nat.prime_two 1 _).mpr ?_⟩
  · change (ZMod.χ₄ (3:ZMod 4) : ℂ) ≠ 1
    have h : ZMod.χ₄ (3:ZMod 4) = -1 := by decide
    rw [h]; norm_num
  · change (ZMod.χ₈ (5:ZMod 8) : ℂ) ≠ 1
    have h : ZMod.χ₈ (5:ZMod 8) = -1 := by decide
    rw [h]; norm_num
  · change (ZMod.χ₈' (5:ZMod 8) : ℂ) ≠ 1
    have h : ZMod.χ₈' (5:ZMod 8) = -1 := by decide
    rw [h]; norm_num

/-- Every primitive character of modulus four is the classical character χ₄. -/
theorem isPrimitive_four_iff_eq (χ : DirichletCharacter ℂ 4) :
    χ.IsPrimitive ↔ χ = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
  let A := {ξ : DirichletCharacter ℂ 4 // ξ.IsPrimitive}
  have hcard : Fintype.card A = 1 := by
    change primitiveCharCount 4 = 1
    simpa using primitiveCharCount_prime_pow_add_two Nat.prime_two 0
  let : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  constructor
  · intro hp
    exact congrArg Subtype.val (Subsingleton.elim (⟨χ,hp⟩ : A) ⟨_,dyadic_quadratic_characters_primitive.1⟩)
  · rintro rfl
    exact dyadic_quadratic_characters_primitive.1

/-- The two primitive characters of modulus eight differ on the residue three. -/
theorem dyadic_eight_characters_ne :
    ZMod.χ₈.ringHomComp (Int.castRingHom ℂ) ≠ ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) := by
  intro he
  have h := DFunLike.congr_fun he (3:ZMod 8)
  change (ZMod.χ₈ (3:ZMod 8) : ℂ) = (ZMod.χ₈' (3:ZMod 8) : ℂ) at h
  have h₁ : ZMod.χ₈ (3:ZMod 8) = -1 := by decide
  have h₂ : ZMod.χ₈' (3:ZMod 8) = 1 := by decide
  norm_num [h₁,h₂] at h

/-- Every primitive character of modulus eight is one of χ₈ and χ₈'. -/
theorem isPrimitive_eight_iff_eq (χ : DirichletCharacter ℂ 8) :
    χ.IsPrimitive ↔ χ = ZMod.χ₈.ringHomComp (Int.castRingHom ℂ) ∨
      χ = ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) := by
  let A := {ξ : DirichletCharacter ℂ 8 // ξ.IsPrimitive}
  let a : A := ⟨_,dyadic_quadratic_characters_primitive.2.1⟩
  let b : A := ⟨_,dyadic_quadratic_characters_primitive.2.2⟩
  have hab : a ≠ b := fun he => dyadic_eight_characters_ne (congrArg Subtype.val he)
  have hcard : Fintype.card A = 2 := by
    change primitiveCharCount 8 = 2
    simpa using primitiveCharCount_prime_pow_add_two Nat.prime_two 1
  have hall : ({a,b} : Finset A) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hab,hcard])
  constructor
  · intro hp
    have hm : (⟨χ,hp⟩ : A) ∈ ({a,b} : Finset A) := hall.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with ha | hb
    · exact Or.inl (congrArg Subtype.val ha)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb))
  · rintro (rfl | rfl)
    · exact dyadic_quadratic_characters_primitive.2.1
    · exact dyadic_quadratic_characters_primitive.2.2

/-- A prime power of positive exponent has a real primitive character exactly
when it is an odd prime, four, or eight. -/
theorem exists_real_primitive_prime_power_iff (hp : p.Prime) (k : ℕ) :
    (∃ χ : DirichletCharacter ℂ (p^(k+1)), IsReal χ ∧ χ.IsPrimitive) ↔
      (p ≠ 2 ∧ k = 0) ∨ (p = 2 ∧ (k = 1 ∨ k = 2)) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p = 2
  · subst p
    simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or]
    match k with
    | 0 =>
      constructor
      · rintro ⟨χ,_,hc⟩
        have hpos : 0 < primitiveCharCount 2 := Fintype.card_pos_iff.mpr ⟨⟨χ,hc⟩⟩
        simp at hpos
      · omega
    | 1 => exact iff_of_true ⟨_, isReal_intCast_character ZMod.χ₄, dyadic_quadratic_characters_primitive.1⟩ (Or.inl rfl)
    | 2 => exact iff_of_true ⟨_, isReal_intCast_character ZMod.χ₈, dyadic_quadratic_characters_primitive.2.1⟩ (Or.inr rfl)
    | j+3 =>
      constructor
      · rintro ⟨χ,hr,hc⟩
        exact (not_isPrimitive_two_pow_of_isReal j hr hc).elim
      · omega
  · simp only [h, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    cases k with
    | zero =>
      rw [show p^(0+1) = p from pow_one p]
      exact iff_of_true ⟨legendreCharacter p, legendreCharacter_real_primitive h⟩ rfl
    | succ j =>
      constructor
      · rintro ⟨χ,hr,hc⟩
        exact (not_isPrimitive_odd_prime_pow_of_isReal hp h j hr hc).elim
      · omega

end AnalyticNumberTheory.DirichletLFunctions

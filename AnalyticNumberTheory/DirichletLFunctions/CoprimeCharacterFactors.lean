import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Factorization of Dirichlet characters over coprime moduli

Conductor divisibility gives the exact conductor of a product with coprime conductors.
For complex characters, injectivity and the totient count then identify the characters
of a product of coprime moduli with pairs of local characters.
-/

noncomputable section

namespace AnalyticNumberTheory.DirichletLFunctions

variable {R : Type*} [CommMonoidWithZero R] {m n q : ℕ}

private theorem conductor_dvd_product_with_inverse (χ ψ : DirichletCharacter R q) :
    χ.conductor ∣ (χ * ψ).conductor * ψ.conductor := by
  have h := (DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans
    (Nat.lcm_dvd_mul _ _)
  simpa only [mul_inv_cancel_right, DirichletCharacter.conductor_inv] using h

/-- At a common level, the conductor of a product equals the product of the conductors
when the two conductors are coprime. -/
theorem conductor_mul_of_coprime (χ ψ : DirichletCharacter R q)
    (h : χ.conductor.Coprime ψ.conductor) : (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm
  · simpa only [h.lcm_eq_mul] using DirichletCharacter.conductor_mul_dvd_lcm_conductor χ ψ
  · apply h.mul_dvd_of_dvd_of_dvd
    · exact h.dvd_of_dvd_mul_right (conductor_dvd_product_with_inverse χ ψ)
    · rw [mul_comm χ ψ]
      exact h.symm.dvd_of_dvd_mul_right (conductor_dvd_product_with_inverse ψ χ)

/-- Multiply characters at levels m and n by lifting both to level mn. -/
def characterProduct (R : Type*) [CommMonoidWithZero R] (m n : ℕ) :
    DirichletCharacter R m × DirichletCharacter R n →* DirichletCharacter R (m*n) where
  toFun p := p.1.changeLevel (Nat.dvd_mul_right m n) * p.2.changeLevel (Nat.dvd_mul_left n m)
  map_one' := by simp
  map_mul' p r := by simp [mul_mul_mul_comm]

/-- The product at level mn agrees pointwise with the two local characters on every
integer, including residues that are nonunits at one of the levels. -/
theorem characterProduct_int [Nontrivial R] (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n)
    (a : ℤ) : characterProduct R m n (χ, ψ) a = χ a * ψ a := by
  by_cases ha : IsCoprime a ((m*n : ℕ):ℤ)
  · change (χ.changeLevel (Nat.dvd_mul_right m n) * ψ.changeLevel (Nat.dvd_mul_left n m)) (a : ZMod (m*n)) = _
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha]
  · rw [((characterProduct R m n (χ, ψ)).apply_eq_zero_iff a).mpr ha]
    rw [Nat.cast_mul, IsCoprime.mul_right_iff] at ha
    by_cases hm : IsCoprime a (m:ℤ)
    · rw [(ψ.apply_eq_zero_iff a).mpr (fun hn => ha ⟨hm,hn⟩), mul_zero]
    · rw [(χ.apply_eq_zero_iff a).mpr hm, zero_mul]

/-- For coprime positive levels, the product character has conductor fχ fψ. -/
theorem conductor_characterProduct [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n) :
    (characterProduct R m n (χ, ψ)).conductor = χ.conductor * ψ.conductor := by
  change (χ.changeLevel _ * ψ.changeLevel _).conductor = _
  rw [conductor_mul_of_coprime, DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_changeLevel]
  simpa only [DirichletCharacter.conductor_changeLevel] using
    Nat.Coprime.of_dvd χ.conductor_dvd_level ψ.conductor_dvd_level h

/-- A product at coprime positive levels is primitive exactly when both local characters
are primitive. This includes a local factor of modulus one. -/
theorem isPrimitive_characterProduct_iff [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ : DirichletCharacter R m) (ψ : DirichletCharacter R n) :
    (characterProduct R m n (χ, ψ)).IsPrimitive ↔ χ.IsPrimitive ∧ ψ.IsPrimitive := by
  simp only [DirichletCharacter.isPrimitive_def, conductor_characterProduct h]
  constructor
  · intro hc
    have hm := h.of_dvd_right ψ.conductor_dvd_level
    have hn := h.symm.of_dvd_right χ.conductor_dvd_level
    exact ⟨Nat.dvd_antisymm χ.conductor_dvd_level
      (hm.dvd_of_dvd_mul_right (hc.symm ▸ Nat.dvd_mul_right m n)),
      Nat.dvd_antisymm ψ.conductor_dvd_level
      (hn.dvd_of_dvd_mul_left (hc.symm ▸ Nat.dvd_mul_left n m))⟩
  · rintro ⟨hm, hn⟩
    rw [hm, hn]

/-- Multiplication at coprime levels identifies pairs of complex characters with
all characters of the product modulus. -/
def coprimeCharacterEquiv [NeZero m] [NeZero n] (h : m.Coprime n) :
    DirichletCharacter ℂ m × DirichletCharacter ℂ n ≃* DirichletCharacter ℂ (m*n) := by
  apply MulEquiv.ofBijective (characterProduct ℂ m n)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨χ,ψ⟩ hp
    have hc := conductor_characterProduct h χ ψ
    rw [hp, DirichletCharacter.conductor_one] at hc
    have hχ : χ.conductor = 1 := Nat.dvd_one.mp (hc.symm ▸ Nat.dvd_mul_right χ.conductor ψ.conductor)
    have hψ : ψ.conductor = 1 := Nat.dvd_one.mp (hc.symm ▸ Nat.dvd_mul_left ψ.conductor χ.conductor)
    exact Prod.ext ((conductor_eq_one_iff χ).mp hχ) ((conductor_eq_one_iff ψ).mp hψ)
  · rw [Fintype.card_prod, card_dirichletCharacter_eq_totient, card_dirichletCharacter_eq_totient,
      card_dirichletCharacter_eq_totient, Nat.totient_mul h]

/-- Each character of a coprime product has a unique ordered pair of local factors. -/
theorem existsUnique_coprime_character_factors [NeZero m] [NeZero n] (h : m.Coprime n)
    (ξ : DirichletCharacter ℂ (m*n)) :
    ∃! p : DirichletCharacter ℂ m × DirichletCharacter ℂ n, characterProduct ℂ m n p = ξ :=
  ⟨(coprimeCharacterEquiv h).symm ξ, (coprimeCharacterEquiv h).apply_symm_apply ξ,
    fun _ hp => (coprimeCharacterEquiv h).injective (hp.trans ((coprimeCharacterEquiv h).apply_symm_apply ξ).symm)⟩

end AnalyticNumberTheory.DirichletLFunctions

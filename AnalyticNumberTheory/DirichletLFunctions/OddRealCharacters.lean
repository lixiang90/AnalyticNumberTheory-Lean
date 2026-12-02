import AnalyticNumberTheory.DirichletLFunctions.JacobiCharacters

/-! # All real Dirichlet characters of odd level

At odd level the conductor of a real character is squarefree and its primitive
character is the Jacobi symbol of that conductor. Thus real characters are in
bijection with squarefree divisors of the level.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q d : ℕ} [NeZero q]

/-- Changing to a positive multiple of the level preserves and reflects reality. -/
theorem isReal_changeLevel_iff (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) :
    IsReal (ψ.changeLevel hd) ↔ IsReal ψ := by
  simp only [isReal_iff_sq_eq_one, ← map_pow, DirichletCharacter.changeLevel_eq_one_iff]

/-- A character is real exactly when its primitive character is real. -/
theorem isReal_primitiveCharacter_iff (χ : DirichletCharacter ℂ q) :
    IsReal χ.primitiveCharacter ↔ IsReal χ := by
  have h := isReal_changeLevel_iff χ.conductor_dvd_level χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at h
  exact h.symm

/-- At odd level a real character has squarefree conductor and its primitive
character is the Jacobi character of that conductor. -/
theorem real_odd_primitiveCharacter (ho : Odd q) {χ : DirichletCharacter ℂ q} (hr : IsReal χ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    Squarefree χ.conductor ∧ χ.primitiveCharacter = jacobiCharacter χ.conductor := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact (real_primitive_odd_iff_jacobiCharacter (ho.of_dvd_nat χ.conductor_dvd_level) _).mp
    ⟨(isReal_primitiveCharacter_iff χ).mpr hr, χ.primitiveCharacter_isPrimitive⟩

/-- The Jacobi character at a divisor, lifted to the ambient level. -/
def inducedJacobiCharacter (hd : d ∣ q) : DirichletCharacter ℂ q :=
  letI : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  (jacobiCharacter d).changeLevel hd

/-- The integer value of the induced Jacobi character is the symbol on units
and zero on the other residue classes of the ambient level. -/
theorem inducedJacobiCharacter_int (hd : d ∣ q) (a : ℤ) :
    inducedJacobiCharacter hd a = if IsCoprime a (q : ℤ) then (jacobiSym a d : ℂ) else 0 := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  by_cases ha : IsCoprime a (q : ℤ)
  · simp only [ha, ite_true, inducedJacobiCharacter, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha,
      jacobiCharacter_int]
  · simp only [ha, ite_false, ((inducedJacobiCharacter hd).apply_eq_zero_iff a).mpr ha]

/-- At odd level the conductor of a lifted squarefree Jacobi character is its denominator. -/
theorem conductor_inducedJacobiCharacter (ho : Odd q) (hd : d ∣ q) (hs : Squarefree d) :
    (inducedJacobiCharacter hd).conductor = d := by
  let : NeZero d := ⟨hs.ne_zero⟩
  rw [inducedJacobiCharacter, DirichletCharacter.conductor_changeLevel]
  exact jacobiCharacter_isPrimitive_of_odd_squarefree (ho.of_dvd_nat hd) hs

/-- Bijection between squarefree divisors and all real characters of a positive odd level.
The inverse sends a real character to its conductor. -/
def oddRealCharacterEquiv (ho : Odd q) :
    (q.divisors.filter Squarefree) ≃ {χ : DirichletCharacter ℂ q // IsReal χ} where
  toFun d := by
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp d.property).1
    let : NeZero (d : ℕ) := ⟨(mem_filter.mp d.property).2.ne_zero⟩
    exact ⟨inducedJacobiCharacter hd, (isReal_changeLevel_iff hd _).mpr (jacobiCharacter_isReal _)⟩
  invFun χ := ⟨χ.val.conductor, mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨χ.val.conductor_dvd_level, NeZero.ne q⟩, (real_odd_primitiveCharacter ho χ.property).1⟩⟩
  left_inv d := by
    apply Subtype.ext
    exact conductor_inducedJacobiCharacter ho _ (mem_filter.mp d.property).2
  right_inv χ := by
    apply Subtype.ext
    change inducedJacobiCharacter χ.val.conductor_dvd_level = χ.val
    rw [inducedJacobiCharacter, ← (real_odd_primitiveCharacter ho χ.property).2, χ.val.changeLevel_primitiveCharacter]

/-- Every real character of positive odd level is induced by a unique squarefree divisor. -/
theorem isReal_odd_iff_existsUnique_jacobi (ho : Odd q) (χ : DirichletCharacter ℂ q) :
    IsReal χ ↔ ∃! d : q.divisors.filter Squarefree,
      inducedJacobiCharacter (Nat.dvd_of_mem_divisors (mem_filter.mp d.property).1) = χ := by
  let E := oddRealCharacterEquiv ho
  constructor
  · intro h
    let X : {ψ : DirichletCharacter ℂ q // IsReal ψ} := ⟨χ, h⟩
    refine ⟨E.symm X, congrArg Subtype.val (E.apply_symm_apply X), ?_⟩
    intro d hd
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext hd
  · rintro ⟨d, hd, _⟩
    exact hd ▸ (E d).property

/-- The number of real characters of an odd level is two to the number of distinct
prime factors. The empty product gives one character at level one. -/
theorem card_real_characters_of_odd (ho : Odd q) :
    Fintype.card {χ : DirichletCharacter ℂ q // IsReal χ} = 2 ^ q.primeFactors.card := by
  rw [← Fintype.card_congr (oddRealCharacterEquiv ho), Fintype.card_coe]
  have h := congrArg Multiset.card (Nat.divisors_filter_squarefree (NeZero.ne q))
  simpa only [Multiset.card_map, Finset.card_val, Finset.card_powerset, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors] using h

end AnalyticNumberTheory.DirichletLFunctions

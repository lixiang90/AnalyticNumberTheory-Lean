import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveConductorSums

/-! # Real characters at the prime two and at general level

The real characters at 2^e are the principal character and the available
lifts of the primitive characters of levels four and eight. The odd part
contributes one independent choice for every distinct odd prime.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Real complex Dirichlet characters, with no primitivity restriction. -/
abbrev RealCharacter (q : ℕ) := {χ : DirichletCharacter ℂ q // IsReal χ}

/-- Number of real Dirichlet characters of a level. -/
def realCharacterCount (q : ℕ) : ℕ := Fintype.card (RealCharacter q)

/-- A modulus has as many real characters as there are primitive real
characters when summed over its divisors. -/
theorem realCharacterCount_eq_sum_divisors (q : ℕ) [NeZero q] :
    realCharacterCount q = ∑ d ∈ q.divisors, realPrimitiveCharCount d := by
  have hcount (n : ℕ) : realPrimitiveCharCount n =
      ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ n => ψ.IsPrimitive), if IsReal ψ then 1 else 0 := by
    rw [realPrimitiveCharCount, Fintype.card_subtype, Finset.card_filter, Finset.sum_filter]
    refine sum_congr rfl fun ψ _ => ?_
    by_cases hr : IsReal ψ <;> by_cases hp : ψ.IsPrimitive <;> simp [hr, hp]
  rw [realCharacterCount, Fintype.card_subtype, Finset.card_filter, sum_by_primitive_conductor,
    ← Finset.sum_attach q.divisors realPrimitiveCharCount]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [isReal_changeLevel_iff]
  exact (hcount d).symm

/-- At a power of two the real characters are exactly the principal character
and the lifts from four or eight whose moduli divide the level. -/
theorem isReal_two_pow_iff (e : ℕ) (χ : DirichletCharacter ℂ (2 ^ e)) :
    IsReal χ ↔ χ = 1 ∨
      (∃ hd : 4 ∣ 2 ^ e, χ = DirichletCharacter.changeLevel hd (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) ∨
      (∃ hd : 8 ∣ 2 ^ e, χ = DirichletCharacter.changeLevel hd (ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)) ∨
        χ = DirichletCharacter.changeLevel hd (ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ))) := by
  constructor
  · intro hr
    have H : ∃ ψ : DirichletCharacter ℂ χ.conductor, IsReal ψ ∧ ψ.IsPrimitive :=
      ⟨χ.primitiveCharacter, (isReal_primitiveCharacter_iff χ).mpr hr, χ.primitiveCharacter_isPrimitive⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp χ.conductor_dvd_level
    have hlev : χ.conductor = 1 ∨ χ.conductor = 4 ∨ χ.conductor = 8 := by
      rw [hj] at H ⊢
      cases j with
      | zero => simp
      | succ k =>
        have hh := (exists_real_primitive_prime_power_iff Nat.prime_two k).mp H
        rcases hh with ⟨hf, _⟩ | ⟨_, hk | hk⟩
        · exact (hf rfl).elim
        · subst k; norm_num
        · subst k; norm_num
    have hdesc (d : ℕ) (hd : χ.conductor = d) :
        ∃ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive ∧
          χ = ψ.changeLevel (hd ▸ χ.conductor_dvd_level) := by
      subst d
      exact ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter.symm⟩
    rcases hlev with h | h | h
    · exact Or.inl ((conductor_eq_one_iff χ).mp h)
    · obtain ⟨ψ, hp, he⟩ := hdesc 4 h
      rw [(isPrimitive_four_iff_eq ψ).mp hp] at he
      exact Or.inr (Or.inl ⟨_, he⟩)
    · obtain ⟨ψ, hp, he⟩ := hdesc 8 h
      rcases (isPrimitive_eight_iff_eq ψ).mp hp with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, Or.inl he⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr he⟩)
  · rintro (rfl | ⟨hd, rfl⟩ | ⟨hd, rfl | rfl⟩)
    · exact (isReal_iff_sq_eq_one _).mpr (one_pow _)
    all_goals exact (isReal_changeLevel_iff hd _).mpr (isReal_intCast_character _)

/-- There are one, two or four real characters at 2^e according as e ≤ 1,
e = 2, or e ≥ 3. -/
theorem realCharacterCount_two_pow (e : ℕ) :
    realCharacterCount (2 ^ e) = if e < 2 then 1 else if e = 2 then 2 else 4 := by
  have hrec (k : ℕ) : realCharacterCount (2 ^ (k+1)) =
      realCharacterCount (2 ^ k) + realPrimitiveCharCount (2 ^ (k+1)) := by
    rw [realCharacterCount_eq_sum_divisors, realCharacterCount_eq_sum_divisors,
      Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ]
  induction e with
  | zero =>
    have h := card_real_characters_of_odd (q := 1) (by decide)
    simpa [realCharacterCount] using h
  | succ k ih =>
    rw [hrec, ih, realPrimitiveCharCount_prime_power Nat.prime_two (Nat.succ_pos k)]
    split_ifs <;> omega

/-- At coprime positive levels, the product character is real if and only if both
local characters are real. -/
theorem isReal_characterProduct_iff {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    IsReal (characterProduct ℂ m n (χ, ψ)) ↔ IsReal χ ∧ IsReal ψ := by
  let E := coprimeCharacterEquiv h
  simp only [isReal_iff_sq_eq_one]
  change E (χ, ψ) ^ 2 = 1 ↔ _
  rw [← map_pow, ← E.map_one, E.injective.eq_iff]
  exact Prod.ext_iff

/-- Multiplication gives a bijection on real characters at coprime levels. -/
def realCharacterCoprimeEquiv {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    RealCharacter m × RealCharacter n ≃ RealCharacter (m * n) := by
  let E := coprimeCharacterEquiv h
  refine {
    toFun := fun x => ⟨E (x.1, x.2), (isReal_characterProduct_iff h _ _).mpr ⟨x.1.property, x.2.property⟩⟩
    invFun := fun χ => ?_
    left_inv := ?_
    right_inv := ?_ }
  · let v := E.symm χ.val
    have hv := (isReal_characterProduct_iff h v.1 v.2).mp (by
      change IsReal (E (E.symm χ.val))
      simpa only [E.apply_symm_apply] using χ.property)
    exact (⟨v.1, hv.1⟩, ⟨v.2, hv.2⟩)
  · rintro ⟨χ, ψ⟩
    have he := E.symm_apply_apply (χ.val, ψ.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro χ
    exact Subtype.ext (E.apply_symm_apply χ.val)

/-- Choose a real character of the dyadic part and a squarefree divisor of the odd part.
These two choices parametrize all real characters of their product. -/
def realCharacterEquiv_twoPow_odd {m : ℕ} [NeZero m] (hm : Odd m) (e : ℕ) :
    RealCharacter (2 ^ e) × (m.divisors.filter Squarefree) ≃ RealCharacter (2 ^ e * m) :=
  (Equiv.prodCongr (Equiv.refl _) (oddRealCharacterEquiv hm)).trans
    (realCharacterCoprimeEquiv (hm.coprime_two_left.pow_left e))

/-- Explicit integer values in the dyadic and odd parametrization. -/
theorem realCharacterEquiv_twoPow_odd_int {m : ℕ} [NeZero m] (hm : Odd m) (e : ℕ)
    (θ : RealCharacter (2 ^ e)) (d : m.divisors.filter Squarefree) (a : ℤ) :
    (realCharacterEquiv_twoPow_odd hm e (θ, d)).val a =
      θ.val a * (if IsCoprime a (m : ℤ) then (jacobiSym a d.val : ℂ) else 0) := by
  change characterProduct ℂ (2 ^ e) m (θ.val, inducedJacobiCharacter
    (Nat.dvd_of_mem_divisors (mem_filter.mp d.property).1)) a = _
  rw [characterProduct_int, inducedJacobiCharacter_int]

/-- For an arbitrary positive level, the odd part contributes two choices per
distinct prime and the 2-adic valuation supplies the dyadic factor. -/
theorem realCharacterCount_eq_oddPart (q : ℕ) [NeZero q] :
    let e := q.factorization 2
    let m := q / 2 ^ e
    realCharacterCount q = (if e < 2 then 1 else if e = 2 then 2 else 4) * 2 ^ m.primeFactors.card := by
  intro e m
  have he : 2 ^ e * m = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
  let : NeZero m := ⟨fun hz => NeZero.ne q (by simpa [hz] using he.symm)⟩
  calc
    realCharacterCount q = realCharacterCount (2 ^ e * m) := congrArg realCharacterCount he.symm
    _ = realCharacterCount (2 ^ e) * realCharacterCount m := by
      unfold realCharacterCount
      rw [← Fintype.card_congr (realCharacterCoprimeEquiv (hcop.pow_left e)), Fintype.card_prod]
    _ = _ := by rw [realCharacterCount_two_pow]; exact congrArg (_ * ·) (card_real_characters_of_odd hcop.odd_of_left)

end AnalyticNumberTheory.DirichletLFunctions

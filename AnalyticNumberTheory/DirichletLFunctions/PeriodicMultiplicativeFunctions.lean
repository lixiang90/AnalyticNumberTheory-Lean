import AnalyticNumberTheory.AnalyticTools.ArithmeticPeriods
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Periodic completely multiplicative functions

If p divides a period q and F(p) is nonzero, complete multiplicativity allows
one to cancel F(p) and shorten the period to q/p. At the least positive period,
this forces precisely the vanishing required of a Dirichlet character.
-/

noncomputable section

open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {R : Type*} [CommGroupWithZero R] {q : ℕ}

/-- A nonzero value at a divisor b of the period q allows the period to be divided by b. -/
theorem period_div_of_mulHom_ne_zero (F : ℕ →* R) (h : Function.Periodic F q)
    {b : ℕ} (hb : b ∣ q) (hn : F b ≠ 0) : Function.Periodic F (q / b) := by
  intro n
  apply mul_left_cancel₀ hn
  rw [← map_mul, ← map_mul, Nat.mul_add, Nat.mul_div_cancel' hb]
  exact h (b * n)

/-- Every prime divisor of the least positive period is a zero. -/
theorem mulHom_prime_eq_zero_of_least_period (F : ℕ →* R)
    (hq : IsLeast {n : ℕ | 0 < n ∧ Function.Periodic F n} q)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ q) : F p = 0 := by
  by_contra hn
  have hpos := Nat.div_pos (Nat.le_of_dvd hq.1.1 hd) hp.pos
  have hle := hq.2 ⟨hpos, period_div_of_mulHom_ne_zero F hq.1.2 hd hn⟩
  exact (Nat.div_lt_self hq.1.1 hp.one_lt).not_ge hle

/-- The character at the least positive period of a completely multiplicative function. -/
def characterOfLeastNatPeriod (F : ℕ →* R) [NeZero q]
    (hq : IsLeast {n : ℕ | 0 < n ∧ Function.Periodic F n} q) : DirichletCharacter R q where
  toFun x := F x.val
  map_one' := by rw [ZMod.val_one_eq_one_mod, hq.1.2.map_mod_nat, map_one]
  map_mul' x y := by rw [ZMod.val_mul, hq.1.2.map_mod_nat, map_mul]
  map_nonunit' x hx := by
    have hnot : ¬ x.val.Coprime q := fun hc => hx
      (ZMod.natCast_zmod_val x ▸ (ZMod.isUnit_iff_coprime x.val q).mpr hc)
    obtain ⟨p, hp, hpx, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    obtain ⟨k, hk⟩ := hpx
    rw [hk, map_mul, mulHom_prime_eq_zero_of_least_period F hq hp hpq, zero_mul]

/-- Agreement with the original function at every natural number, including nonunits. -/
theorem characterOfLeastNatPeriod_nat (F : ℕ →* R) [NeZero q]
    (hq : IsLeast {n : ℕ | 0 < n ∧ Function.Periodic F n} q) (a : ℕ) :
    characterOfLeastNatPeriod F hq a = F a := by
  change F (a : ZMod q).val = F a
  rw [ZMod.val_natCast, hq.1.2.map_mod_nat]

/-- A periodic completely multiplicative function on the naturals is a unique
Dirichlet character at its least positive period, which divides the given period. -/
theorem exists_character_of_periodic_mulHom (F : ℕ →* R) (hq : 0 < q)
    (h : Function.Periodic F q) :
    ∃ m : ℕ, IsLeast {T : ℕ | 0 < T ∧ Function.Periodic F T} m ∧ m ∣ q ∧
      ∃! χ : DirichletCharacter R m, ∀ n : ℕ, χ n = F n := by
  obtain ⟨m, hm, hd⟩ := exists_isLeast_nat_period hq h
  let : NeZero m := ⟨hm.1.1.ne'⟩
  refine ⟨m, hm, (hd q).mp h, characterOfLeastNatPeriod F hm, characterOfLeastNatPeriod_nat F hm, ?_⟩
  intro ψ hψ
  apply MulChar.ext'
  intro x
  rw [← ZMod.natCast_zmod_val x, hψ, characterOfLeastNatPeriod_nat]

/-- A nonzero completely multiplicative function on all integers with a positive
period is the unique Dirichlet character of its least positive period. -/
theorem exists_character_of_periodic_completelyMultiplicative (f : ℤ → R)
    (hmul : ∀ a b, f (a * b) = f a * f b) (hne : ∃ a, f a ≠ 0)
    (hq : 0 < q) (hp : Function.Periodic f (q : ℤ)) :
    ∃ m : ℕ, IsLeast {T : ℕ | 0 < T ∧ Function.Periodic f (T : ℤ)} m ∧ m ∣ q ∧
      ∃! χ : DirichletCharacter R m, ∀ a : ℤ, χ a = f a := by
  let : NeZero q := ⟨hq.ne'⟩
  have h1 : f 1 = 1 := by
    obtain ⟨a, ha⟩ := hne
    apply mul_right_cancel₀ ha
    rw [← hmul, one_mul, one_mul]
  let F : ℕ →* R := {
    toFun := fun n => f n
    map_one' := by simpa only [Nat.cast_one] using h1
    map_mul' := fun a b => by simpa only [Nat.cast_mul] using hmul (a : ℤ) (b : ℤ) }
  have hn : Function.Periodic F q := (int_period_iff_nat_restriction hp q).mp hp
  obtain ⟨m, hm, hd, χ, hχ, huniq⟩ := exists_character_of_periodic_mulHom F hq hn
  let : NeZero m := ⟨hm.1.1.ne'⟩
  have hmi := (int_period_iff_nat_restriction hp m).mpr hm.1.2
  refine ⟨m, ⟨⟨hm.1.1, hmi⟩, fun T hT => hm.2 ⟨hT.1, (int_period_iff_nat_restriction hp T).mp hT.2⟩⟩,
    hd, χ, ?_, ?_⟩
  · intro a
    let b := (a : ZMod m).val
    have hb : (b : ℤ) ≡ a [ZMOD (m : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
      simp [b]
    calc
      χ (a : ZMod m) = χ (b : ZMod m) := by simp [b]
      _ = f (b : ℤ) := hχ b
      _ = f a := eq_of_int_modEq_of_period hmi hb
  · intro ψ hψ
    apply huniq
    intro n
    change ψ (n : ZMod m) = f (n : ℤ)
    simpa only [Int.cast_natCast] using hψ (n : ℤ)

end AnalyticNumberTheory.DirichletLFunctions

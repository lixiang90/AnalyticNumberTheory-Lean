import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic

/-! # Additive periods of arithmetic functions -/

namespace AnalyticNumberTheory.AnalyticTools

variable {α : Type*}

/-- A periodic function on the integers has equal values on congruent arguments. -/
theorem eq_of_int_modEq_of_period {F : ℤ → α} {q : ℕ} (h : Function.Periodic F (q : ℤ))
    {x y : ℤ} (hxy : x ≡ y [ZMOD (q : ℤ)]) : F x = F y := by
  obtain ⟨k, hk⟩ := hxy.dvd
  have he : y = x + k * (q : ℤ) := by rw [mul_comm]; omega
  rw [he]
  simpa only [Int.cast_id] using (h.int_mul k x).symm

/-- For a function already periodic on the integers, each natural shift is a period
if and only if it is a period on the nonnegative arguments. -/
theorem int_period_iff_nat_restriction {q : ℕ} [NeZero q] {F : ℤ → α}
    (hq : Function.Periodic F (q : ℤ)) (T : ℕ) :
    Function.Periodic F (T : ℤ) ↔ Function.Periodic (fun n : ℕ => F n) T := by
  constructor
  · intro h n
    simpa only [Nat.cast_add] using h (n : ℤ)
  · intro h a
    let b := (a : ZMod q).val
    have hb : a ≡ (b : ℤ) [ZMOD (q : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
      simp [b]
    calc
      F (a + (T : ℤ)) = F ((b : ℤ) + (T : ℤ)) := eq_of_int_modEq_of_period hq (hb.add (Int.ModEq.refl _))
      _ = F (b : ℤ) := by simpa only [Nat.cast_add] using h b
      _ = F a := (eq_of_int_modEq_of_period hq hb).symm

/-- A least positive period divides every period, including zero. -/
theorem least_nat_period_dvd {F : ℕ → α} {m T : ℕ}
    (hm : IsLeast {n : ℕ | 0 < n ∧ Function.Periodic F n} m) (hT : Function.Periodic F T) : m ∣ T := by
  have hr : Function.Periodic F (T % m) := by
    intro a
    calc
      F (a + T % m) = F ((a + T % m) % m) := (hm.1.2.map_mod_nat _).symm
      _ = F ((a + T) % m) := by rw [Nat.add_mod_mod]
      _ = F (a + T) := hm.1.2.map_mod_nat _
      _ = F a := hT a
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  exact (Nat.mod_lt T hm.1.1).not_ge (hm.2 ⟨Nat.pos_of_ne_zero h, hr⟩)

/-- Every function on the naturals admitting a positive period has a least positive
period, and its natural periods are exactly the multiples of that number. -/
theorem exists_isLeast_nat_period {F : ℕ → α} {q : ℕ} (hq : 0 < q) (h : Function.Periodic F q) :
    ∃ m : ℕ, IsLeast {T : ℕ | 0 < T ∧ Function.Periodic F T} m ∧
      ∀ T : ℕ, Function.Periodic F T ↔ m ∣ T := by
  classical
  have H : ∃ T : ℕ, 0 < T ∧ Function.Periodic F T := ⟨q, hq, h⟩
  have hm : IsLeast {T : ℕ | 0 < T ∧ Function.Periodic F T} (Nat.find H) :=
    ⟨Nat.find_spec H, fun _ hT => Nat.find_min' H hT⟩
  refine ⟨Nat.find H, hm, fun T => ⟨least_nat_period_dvd hm, ?_⟩⟩
  rintro ⟨k, rfl⟩
  simpa only [Nat.cast_id, mul_comm k] using hm.1.2.nat_mul k

end AnalyticNumberTheory.AnalyticTools

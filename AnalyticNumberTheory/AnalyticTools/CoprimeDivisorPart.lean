import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Divisors

/-! # The largest divisor coprime to a given integer

Taking the least common multiple of all eligible divisors retains each
admissible prime power to its full exponent in the original level.
-/

open Finset

namespace AnalyticNumberTheory.AnalyticTools

/-- The largest divisor of a positive q coprime to m. -/
def coprimeDivisorPart (q m : ℕ) : ℕ :=
  (q.divisors.filter (fun d => d.Coprime m)).lcm id

/-- The coprime part divides the original level. -/
theorem coprimeDivisorPart_dvd (q m : ℕ) : coprimeDivisorPart q m ∣ q :=
  lcm_dvd fun _ hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1

/-- Every prime dividing the selected part avoids the second argument. -/
theorem coprimeDivisorPart_coprime (q m : ℕ) : (coprimeDivisorPart q m).Coprime m := by
  let S := q.divisors.filter (fun d => d.Coprime m)
  exact Nat.Coprime.of_dvd_left (S.lcm_dvd_prod id)
    (Nat.coprime_prod_left_iff.mpr fun d hd => (mem_filter.mp hd).2)

/-- Divisibility by the coprime part amounts to divisibility by q and coprimality to m. -/
theorem dvd_coprimeDivisorPart_iff {q m d : ℕ} (hq : q ≠ 0) :
    d ∣ coprimeDivisorPart q m ↔ d ∣ q ∧ d.Coprime m := by
  constructor
  · intro hd
    exact ⟨hd.trans (coprimeDivisorPart_dvd q m), Nat.Coprime.of_dvd_left hd (coprimeDivisorPart_coprime q m)⟩
  · rintro ⟨hd, hc⟩
    exact dvd_lcm (f := id) (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hq⟩, hc⟩)

/-- Filtering the divisors of q by coprimality gives the entire divisor set of its coprime part. -/
theorem divisors_coprimeDivisorPart {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (coprimeDivisorPart q m).divisors = q.divisors.filter (fun d => d.Coprime m) := by
  have hpos := Nat.pos_of_dvd_of_pos (coprimeDivisorPart_dvd q m) (Nat.pos_of_ne_zero hq)
  ext d
  simp [Nat.mem_divisors, hq, hpos.ne', dvd_coprimeDivisorPart_iff hq]

end AnalyticNumberTheory.AnalyticTools

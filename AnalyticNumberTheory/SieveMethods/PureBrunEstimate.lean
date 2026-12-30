import AnalyticNumberTheory.SieveMethods.PureBrunPrimeBounds
import AnalyticNumberTheory.SieveMethods.PureBrunTruncation

/-! # The pure Brun estimate with a growing truncation order -/

noncomputable section
open Finset Filter Real
namespace AnalyticNumberTheory.SieveMethods

/-- The continuous order for the pure sieve. The proof truncates at the
next integer and uses the adjacent order for the other inequality. -/
def pureBrunOrder (A B u z : ℝ) : ℝ := A*B*(1+Real.log (Real.log z))/u

/-- Bounds needed at a cutoff for the extreme case of a remainder as
large as the number of excluded classes. The local survival is at least 1/B. -/
def SieveData.pureBrunBounds (s : SieveData) (z A B : ℝ) : Prop :=
  (∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z) ∧
  (∀ p∈(s.prodPrimes z).primeFactors, s.omega p ≤ A) ∧
  (∀ p∈(s.prodPrimes z).primeFactors, B⁻¹ ≤ 1-s.density p) ∧
  (∀ d∈(s.prodPrimes z).divisors, |s.rem d| ≤ s.omega d)

/-- Uniform pure Brun estimate. Writing T = AB(1+log log z)/u and
Q = u exp(1+u) < 1, the main-term error is at most |X| V Q^T and
the arithmetic error at most z^(1+T). -/
theorem eventually_pure_brun_estimate {A B u : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : 0 < u) (hQ : u*Real.exp (1+u) < 1) :
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData, s.pureBrunBounds z A B →
      |(siftedCount s.A s.prodPrimes z:ℝ)-s.X*s.eulerProd z| ≤
        |s.X| * s.eulerProd z * (u*Real.exp (1+u))^(pureBrunOrder A B u z) +
        z^(1+pureBrunOrder A B u z) := by
  have hu₁ : u ≤ 1 := le_trans
    (le_mul_of_one_le_right hu.le (Real.one_le_exp (by linarith : 0 ≤ 1+u))) hQ.le
  filter_upwards [eventually_one_add_sum_omega_le hA,eventually_log_inv_eulerProd_le hA hB,
    eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hsum hlog hz hl
  intro s hs
  obtain ⟨hpz,hω,hb,hr⟩ := hs
  let T := pureBrunOrder A B u z
  let k := ⌊T⌋₊+1
  have hT : 0 ≤ T := by
    have := Real.log_nonneg hl
    dsimp [T,pureBrunOrder]
    positivity
  have hlow : T ≤ (k:ℝ) := by simpa [k] using (Nat.lt_floor_add_one T).le
  have hhigh : (k:ℝ) ≤ 1+T := by
    dsimp [k]
    push_cast
    linarith [Nat.floor_le hT]
  have hL : Real.log ((s.eulerProd z)⁻¹) ≤ u*k := by
    apply (hlog s hpz hω hb).trans
    rw [mul_comm u]
    exact (div_le_iff₀ hu).mp hlow
  apply (brun_pure_order_bound s z (by dsimp [k]; omega : 1 ≤ k) hu hu₁ hL hr).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (s.eulerProd_pos z).le)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hQ.le hlow
  · have h₀ : 0 ≤ 1+∑ p∈(s.prodPrimes z).primeFactors,s.omega p := add_nonneg zero_le_one
      (Finset.sum_nonneg fun p hp => s.omega_nonneg_of_prime p (Nat.prime_of_mem_primeFactors hp))
    apply (pow_le_pow_left₀ h₀ (hsum s hpz hω) k).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz hhigh

end AnalyticNumberTheory.SieveMethods

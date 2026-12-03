import AnalyticNumberTheory.PrimeDistribution.ReducedPrimeClassMoments
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfiszEndpoints
import AnalyticNumberTheory.PrimeDistribution.UniformThetaRemainder

/-! # Strict prime cutoffs in a reduced residue class -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- The first Chebyshev sum over p < y in a single residue class. -/
def strictThetaAP (y : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => (p : ℝ) < y ∧ p ≡ a [MOD q]), Real.log p

/-- A strict partial sum can be formed using any fixed larger set of primes. -/
theorem strictThetaAP_eq_filter {y x : ℝ} (hyx : y ≤ x) (q a : ℕ) :
    strictThetaAP y q a = ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => (p : ℝ) < y ∧ p ≡ a [MOD q]), Real.log p := by
  unfold strictThetaAP
  congr 1
  ext p
  simp only [mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨h.1.1.trans (Nat.floor_mono hyx),h.1.2⟩,h.2⟩,
    fun h => ⟨⟨Nat.le_floor h.2.1.le,h.1.2⟩,h.2⟩⟩

/-- Shifting the closed threshold by one brackets the strict sum, including
the entire initial range 0 ≤ y ≤ 1. -/
theorem strictThetaAP_between {y : ℝ} (hy : 0 ≤ y) (q a : ℕ) :
    thetaAP (max (y-1) 0) q a ≤ strictThetaAP y q a ∧ strictThetaAP y q a ≤ thetaAP y q a := by
  let t := max (y-1) 0
  have ht : 0 ≤ t := le_max_right ..
  have hty : t ≤ y := max_le (by linarith) hy
  have logpos {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  rw [← primeClassSum_log t,primeClassSum_eq_primesLE_filter,←primeClassSum_log y,primeClassSum_eq_primesLE_filter,
    strictThetaAP]
  constructor
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hm⟩ := mem_filter.mp hp
      obtain ⟨hpt,hprime⟩ := Nat.mem_primesLE.mp hp
      have he := (Nat.cast_le.mpr hpt).trans (Nat.floor_le ht)
      have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      have hpy : (p : ℝ) < y := by
        rcases le_max_iff.mp he with h | h
        · linarith
        · linarith
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpt.trans (Nat.floor_mono hty),hprime⟩,hpy,hm⟩
    · exact fun p hp _ => logpos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
    · exact fun p hp _ => logpos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)

/-- The Siegel–Walfisz estimate with an arbitrary inverse-logarithm saving
also holds simultaneously for all strict thresholds in [0,x]. -/
theorem siegelWalfisz_strictThetaAP_uniform {A : ℝ} (hA : 0 ≤ A) (R : ℝ) :
    ∃ C > 0, ∀ {x y : ℝ} {q a : ℕ} [NeZero q], 3 ≤ x → (q : ℝ) ≤ (Real.log x)^A →
      a.Coprime q → 0 ≤ y → y ≤ x → |strictThetaAP y q a-y/q.totient| ≤ C*x/(Real.log x)^R := by
  obtain ⟨B,hB,HB⟩ := siegelWalfisz_thetaAP_uniform_log_power hA R
  obtain ⟨K,hK,HK⟩ := theta_remainder_add_log_uniform R
  refine ⟨B+K,by positivity,?_⟩
  intro x y q a _ hx hq ha hy hyx
  let t := max (y-1) 0
  have ht : 0 ≤ t := le_max_right ..
  have hty : t ≤ y := max_le (by linarith) hy
  have hw := strictThetaAP_between hy q a
  have hlo := (abs_le.mp (HB hx hq ha ht (hty.trans hyx))).1
  have hup := (abs_le.mp (HB hx hq ha hy hyx)).2
  have hunit := HK hx (by linarith : 1 ≤ x) le_rfl
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hgap : y/q.totient-t/q.totient ≤ 1 := by
    rw [←sub_div]
    exact (div_le_self (sub_nonneg.mpr hty) hφ).trans (by linarith only [show y-1 ≤ t from le_max_left ..])
  have hmain : (B+K)*x/(Real.log x)^R = B*x/(Real.log x)^R+K*x/(Real.log x)^R := by ring
  rw [hmain,abs_le]
  change thetaAP t q a ≤ strictThetaAP y q a ∧ _ at hw
  constructor <;> linarith only [hw.1,hw.2,hlo,hup,hunit,hgap,hlog,abs_nonneg (Chebyshev.theta x-x)]

end AnalyticNumberTheory.PrimeDistribution

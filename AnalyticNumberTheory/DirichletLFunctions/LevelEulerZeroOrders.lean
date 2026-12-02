import AnalyticNumberTheory.DirichletSeries.LocalEulerZeros
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteProductOrders
import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Zeros and their orders under a change of character level

A prime dividing the new modulus adds exactly one to the order
at s if p^s = χ(p). All such zeros lie on the imaginary axis.
-/

noncomputable section

open Complex Filter Finset
open scoped Topology Classical
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

variable {d q : ℕ} [NeZero d] [NeZero q]

/-- Prime divisors of a new level whose removed Euler factor vanishes at s. -/
def levelEulerZeroPrimes (χ : DirichletCharacter ℂ d) (q : ℕ) (s : ℂ) : Finset ℕ :=
  q.primeFactors.filter fun p => (p : ℂ)^s = χ p

/-- Outside the imaginary axis no prime removed by a level change contributes a zero. -/
theorem levelEulerZeroPrimes_eq_empty_of_re_ne_zero (χ : DirichletCharacter ℂ d) (q : ℕ)
    {s : ℂ} (hσ : s.re ≠ 0) : levelEulerZeroPrimes χ q s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hmem, he⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hpow : (p : ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hprime.ne_zero))
  have hn := norm_char_eq_one_of_coprime χ ((char_nat_ne_zero_iff_coprime χ p).mp (he ▸ hpow))
  have hr := localEulerFactor_zero_re hprime.one_lt ((localEulerFactor_eq_zero_iff hprime.pos _ _).mpr he)
  exact hσ (by simpa [hn] using hr)

/-- Raising the level introduces exactly the zeros of the removed Euler factors. -/
theorem LFunction_changeLevel_eq_zero_iff (hdq : d ∣ q) (χ : DirichletCharacter ℂ d) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) :
    (χ.changeLevel hdq).LFunction s = 0 ↔ χ.LFunction s = 0 ∨ (levelEulerZeroPrimes χ q s).Nonempty := by
  rw [LFunction_changeLevel_eq hdq χ h, mul_eq_zero, Finset.prod_eq_zero_iff]
  apply or_congr_right
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, mem_filter.mpr ⟨hp, (localEulerFactor_eq_zero_iff (Nat.prime_of_mem_primeFactors hp).pos _ _).mp he⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hmem, he⟩ := mem_filter.mp hp
    exact ⟨p, hmem, (localEulerFactor_eq_zero_iff (Nat.prime_of_mem_primeFactors hmem).pos _ _).mpr he⟩

/-- The analytic order gained in a change of level is the number of prime divisors solving p^s = χ(p). -/
theorem analyticOrderAt_LFunction_changeLevel (hdq : d ∣ q) (χ : DirichletCharacter ℂ d) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) :
    analyticOrderAt (χ.changeLevel hdq).LFunction s =
      analyticOrderAt χ.LFunction s + ((levelEulerZeroPrimes χ q s).card : ℕ∞) := by
  have hreg : ∀ᶠ w : ℂ in 𝓝 s, χ ≠ 1 ∨ w ≠ 1 := by
    rcases h with hχ | hs
    · exact Eventually.of_forall fun _ => Or.inl hχ
    · filter_upwards [isOpen_ne.mem_nhds hs] with w hw using Or.inr hw
  have hL : AnalyticAt ℂ χ.LFunction s := analyticAt_iff_eventually_differentiableAt.mpr
    (hreg.mono fun w hw => χ.differentiableAt_LFunction w hw.symm)
  let F (p : ℕ) := localEulerFactor p (χ p)
  have hE (p : ℕ) (hp : p ∈ q.primeFactors) : AnalyticAt ℂ (F p) s :=
    analyticAt_localEulerFactor (Nat.prime_of_mem_primeFactors hp).pos _ _
  have he : (χ.changeLevel hdq).LFunction =ᶠ[𝓝 s] (fun w => χ.LFunction w * ∏ p ∈ q.primeFactors, F p w) :=
    hreg.mono fun w hw => LFunction_changeLevel_eq hdq χ hw
  have hsimp (p : ℕ) (hp : p ∈ q.primeFactors) (hz : F p s = 0) : analyticOrderAt (F p) s = 1 := by
    rw [analyticOrderAt_localEulerFactor (Nat.prime_of_mem_primeFactors hp).one_lt, ite_eq_left hz]
  have hS : (q.primeFactors.filter fun p => F p s = 0) = levelEulerZeroPrimes χ q s := by
    apply filter_congr
    intro p hp
    exact localEulerFactor_eq_zero_iff (Nat.prime_of_mem_primeFactors hp).pos _ _
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hL (q.primeFactors.analyticAt_fun_prod hE),
    analyticOrderAt_finset_prod_simple q.primeFactors F s hE hsimp, hS]

/-- Away from the imaginary axis a change of level preserves zeros and their full multiplicities. -/
theorem LFunction_changeLevel_off_imaginary_axis (hdq : d ∣ q) (χ : DirichletCharacter ℂ d) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) (hσ : s.re ≠ 0) :
    ((χ.changeLevel hdq).LFunction s = 0 ↔ χ.LFunction s = 0) ∧
      analyticOrderAt (χ.changeLevel hdq).LFunction s = analyticOrderAt χ.LFunction s := by
  simp [LFunction_changeLevel_eq_zero_iff hdq χ h, analyticOrderAt_LFunction_changeLevel hdq χ h,
    levelEulerZeroPrimes_eq_empty_of_re_ne_zero χ q hσ]

end AnalyticNumberTheory.DirichletLFunctions

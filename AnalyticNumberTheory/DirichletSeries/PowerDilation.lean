import AnalyticNumberTheory.DirichletSeries.Operations
import Mathlib.Data.Nat.Factorization.Root

/-! # Moving coefficients to kth powers and summing over power divisors -/

noncomputable section
open Complex
open scoped LSeries.notation

namespace AnalyticNumberTheory.DirichletSeries

variable {k : ℕ}

/-- Move the coefficient at m to m^k for m positive, and put zero off this support. -/
def powDilate (k : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ (Nat.floorRoot k n) ^ k = n then f (Nat.floorRoot k n) else 0

/-- Dilation at a positive perfect kth power recovers its coefficient. -/
theorem powDilate_pow (hk : k ≠ 0) (f : ℕ → ℂ) {m : ℕ} (hm : m ≠ 0) :
    powDilate k f (m ^ k) = f m := by
  rw [powDilate,Nat.floorRoot_pow_self hk,ite_eq_left ⟨pow_ne_zero k hm,rfl⟩]

/-- Exponent two gives the square dilation defined using the natural square root. -/
theorem powDilate_two (f : ℕ → ℂ) : powDilate 2 f = sqDilate f := by
  funext n
  by_cases hn : n = 0
  · simp [hn,powDilate,sqDilate]
  by_cases h : IsSquare n
  · obtain ⟨m,rfl⟩ := h
    have hm := left_ne_zero_of_mul hn
    rw [← sq,powDilate_pow two_ne_zero f hm]
    rw [sq,sqDilate,ite_eq_left ⟨hn,⟨m,rfl⟩⟩,Nat.sqrt_eq]
  · have he : Nat.floorRoot 2 n ^ 2 ≠ n := fun he => h ⟨_,he.symm.trans (sq _)⟩
    simp [sqDilate,powDilate,he,h]

/-- The mth term at ks is the term with index m^k in the dilated series at s. -/
theorem term_powDilate_pow (hk : k ≠ 0) (f : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term (powDilate k f) s (m ^ k) = LSeries.term f (k * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [zero_pow hk]
  rw [LSeries.term_of_ne_zero (pow_ne_zero k hm),LSeries.term_of_ne_zero hm,
    powDilate_pow hk f hm,Nat.cast_pow,Complex.natCast_cpow_natCast_mul]

private theorem term_powDilate_eq_zero (k : ℕ) (f : ℕ → ℂ) (s : ℂ) {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ => m ^ k)) : LSeries.term (powDilate k f) s n = 0 := by
  have he : Nat.floorRoot k n ^ k ≠ n := fun h => hn ⟨_,h⟩
  simp [LSeries.term,powDilate,he]

/-- Dilation preserves absolute convergence under the change of variable s ↦ ks. -/
theorem LSeriesSummable_powDilate_iff (hk : k ≠ 0) (f : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (powDilate k f) s ↔ LSeriesSummable f (k * s) := by
  have hinj : Function.Injective (fun m : ℕ => m ^ k) := Nat.pow_left_injective hk
  rw [LSeriesSummable,LSeriesSummable,
    ← hinj.summable_iff (f := LSeries.term (powDilate k f) s)
      (fun _ hn => term_powDilate_eq_zero k f s hn)]
  exact summable_congr (term_powDilate_pow hk f s)

/-- Reindexing the series along kth powers implements substitution of ks for s. -/
theorem LSeries_powDilate (hk : k ≠ 0) (f : ℕ → ℂ) (s : ℂ) :
    LSeries (powDilate k f) s = LSeries f (k * s) := by
  have hinj : Function.Injective (fun m : ℕ => m ^ k) := Nat.pow_left_injective hk
  have hs : Function.support (LSeries.term (powDilate k f) s) ⊆
      Set.range (fun m : ℕ => m ^ k) := by
    intro n hn
    by_contra h
    exact hn (term_powDilate_eq_zero k f s h)
  rw [LSeries,LSeries,← hinj.tsum_eq hs]
  exact tsum_congr (term_powDilate_pow hk f s)

/-- Dirichlet convolution with the constant sequence one is divisor summation. -/
theorem convolution_one_eq_divisorSum (f : ℕ → ℂ) :
    f ⍟ 1 = fun n => ∑ d ∈ n.divisors, f d := by
  funext n
  rw [LSeries.convolution_def]
  simpa only [Pi.one_apply,mul_one] using Nat.sum_divisorsAntidiagonal
    (f := fun d _ => f d) (n := n)

/-- Multiplication by zeta forms the series of the sums of f over divisors. -/
theorem LSeries_divisorSum {s : ℂ} (hs : 1 < s.re) {f : ℕ → ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n => ∑ d ∈ n.divisors, f d) s ∧
      LSeries (fun n => ∑ d ∈ n.divisors, f d) s = riemannZeta s * LSeries f s := by
  have h := LSeriesSummable_one_iff.mpr hs
  rw [← convolution_one_eq_divisorSum]
  exact ⟨hf.convolution h,by rw [LSeries_convolution' hf h,LSeries_one_eq_riemannZeta hs,mul_comm]⟩

/-- Summing dilated coefficients over divisors of n is the same as summing
the original coefficients over all bases of kth-power divisors of n. -/
theorem sum_divisors_powDilate (hk : k ≠ 0) (f : ℕ → ℂ) (n : ℕ) :
    ∑ d ∈ n.divisors, powDilate k f d = ∑ m ∈ (Nat.floorRoot k n).divisors, f m := by
  let D := (Nat.floorRoot k n).divisors
  have hsub : D.image (fun m => m^k) ⊆ n.divisors := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hdvd,hne⟩ := Nat.mem_divisors.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mpr hdvd,
      (Nat.floorRoot_ne_zero.mp hne).2⟩
  rw [← Finset.sum_subset hsub,Finset.sum_image (Nat.pow_left_injective hk).injOn]
  · refine Finset.sum_congr rfl fun m hm => powDilate_pow hk f ?_
    exact ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hm).2 (Nat.mem_divisors.mp hm).1
  · intro d hd hd'
    unfold powDilate
    refine ite_eq_right fun h => hd' (Finset.mem_image.mpr ⟨Nat.floorRoot k d,?_,h.2⟩)
    obtain ⟨hdvd,hne⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (h.2.symm ▸ hdvd),
      Nat.floorRoot_ne_zero.mpr ⟨hk,hne⟩⟩

/-- The general product formula ζ(s) D_f(ks) with an arbitrary weight f. -/
theorem LSeries_powerDivisorSum (hk : k ≠ 0) {s : ℂ} (hs : 1 < s.re)
    {f : ℕ → ℂ} (hf : LSeriesSummable f (k * s)) :
    LSeriesSummable (fun n => ∑ m ∈ (Nat.floorRoot k n).divisors, f m) s ∧
      LSeries (fun n => ∑ m ∈ (Nat.floorRoot k n).divisors, f m) s =
        riemannZeta s * LSeries f (k * s) := by
  have h := LSeries_divisorSum hs ((LSeriesSummable_powDilate_iff hk f s).mpr hf)
  simpa only [sum_divisors_powDilate hk,LSeries_powDilate hk] using h

end AnalyticNumberTheory.DirichletSeries

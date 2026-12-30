import AnalyticNumberTheory.AnalyticTools.Gamma.InfiniteProducts
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Conditional convergence of complex products in natural order

The limit is required to be nonzero. The logarithm of an early partial
product may jump across the branch cut, so normalize by the limit and
use logarithms of consecutive ratios only on a tail.
-/

noncomputable section
open Filter Function Complex Finset
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Convergence of the initial products to a nonzero complex number.
This definition allows conditionally convergent products. -/
structure HasOrderedProduct (f : ℕ → ℂ) (z : ℂ) : Prop where
  /-- The limiting product is nonzero. -/
  ne_zero : z ≠ 0
  /-- The factors are included in their natural order. -/
  tendsto : Tendsto (fun N => ∏ n ∈ range N, f n) atTop (𝓝 z)

variable {f g : ℕ → ℂ} {z w : ℂ}

/-- No factor of a product with nonzero limit can vanish. -/
theorem HasOrderedProduct.factor_ne_zero (H : HasOrderedProduct f z) (n : ℕ) : f n ≠ 0 := by
  intro hn
  apply H.ne_zero
  refine tendsto_nhds_unique H.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with N hN
  exact (prod_eq_zero (mem_range.mpr hN) hn).symm

/-- The quotient of consecutive partial products tends to one. -/
theorem HasOrderedProduct.tendsto_one (H : HasOrderedProduct f z) : Tendsto f atTop (𝓝 1) := by
  have ht := (H.tendsto.comp (tendsto_add_atTop_nat 1)).div H.tendsto H.ne_zero
  rw [div_self H.ne_zero] at ht
  apply ht.congr
  intro n
  have hp : (∏ i ∈ range n, f i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => H.factor_ne_zero i
  change (∏ i ∈ range (n+1), f i) / (∏ i ∈ range n, f i) = f n
  rw [prod_range_succ]
  exact mul_div_cancel_left₀ _ hp

/-- For a product of terms of the form one plus an increment, the
increments necessarily tend to zero. -/
theorem HasOrderedProduct.tendsto_zero_of_one_add {u : ℕ → ℂ}
    (H : HasOrderedProduct (fun n => 1 + u n) z) : Tendsto u atTop (𝓝 0) := by
  simpa using H.tendsto_one.sub_const 1

/-- Replacing an initial block by nonzero factors multiplies the limit
by the ratio of the two initial products. -/
theorem HasOrderedProduct.replace_initial (H : HasOrderedProduct f z) (N : ℕ)
    (hg : ∀ n < N, g n ≠ 0) (ht : ∀ n ≥ N, g n = f n) :
    HasOrderedProduct g (((∏ n ∈ range N, g n) / ∏ n ∈ range N, f n) * z) := by
  have hp : (∏ i ∈ range N, f i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => H.factor_ne_zero i
  have hq : (∏ i ∈ range N, g i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => hg i (mem_range.mp hi)
  refine ⟨mul_ne_zero (div_ne_zero hq hp) H.ne_zero, (H.tendsto.const_mul _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prod_range_add, prod_range_add, ← mul_assoc, div_mul_cancel₀ _ hp]
  exact congrArg _ (prod_congr rfl fun i _ => (ht (N+i) (Nat.le_add_right N i)).symm)

/-- The exponential of a finite sum of principal logarithms is the
corresponding partial product, without any restriction on the arguments. -/
theorem exp_sum_range_log (hf : ∀ n, f n ≠ 0) (N : ℕ) :
    exp (∑ n ∈ range N, log (f n)) = ∏ n ∈ range N, f n := by
  rw [exp_sum]
  exact prod_congr rfl fun i _ => exp_log (hf i)

/-- A convergent series of principal logarithms gives a convergent product. -/
theorem hasOrderedProduct_of_tendsto_log (hf : ∀ n, f n ≠ 0)
    (hs : Tendsto (fun N => ∑ n ∈ range N, log (f n)) atTop (𝓝 w)) :
    HasOrderedProduct f (exp w) :=
  ⟨exp_ne_zero _, hs.cexp.congr (exp_sum_range_log hf)⟩

private theorem tendsto_log_normalized (H : HasOrderedProduct f z) :
    Tendsto (fun N => log ((∏ n ∈ range N, f n) / z)) atTop (𝓝 0) := by
  have ht := H.tendsto.div_const z
  rw [div_self H.ne_zero] at ht
  simpa only [log_one] using ht.clog one_mem_slitPlane

/-- Once normalized partial products are sufficiently close to one, the
difference of two consecutive principal logarithms is the logarithm of
the new factor, with no extra multiple of two pi times i. -/
theorem HasOrderedProduct.eventually_log_ratio (H : HasOrderedProduct f z) :
    ∀ᶠ N in atTop, log (f N) = log ((∏ n ∈ range (N+1), f n) / z) -
      log ((∏ n ∈ range N, f n) / z) := by
  let P (N : ℕ) := ∏ n ∈ range N, f n
  let d (N : ℕ) := log (P (N+1) / z) - log (P N / z)
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht := tendsto_log_normalized H
    simpa only [sub_zero, d, P, comp_def] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  have hi : Tendsto (fun n => (d n).im) atTop (𝓝 0) := by
    simpa only [zero_im, comp_def] using (continuous_im.tendsto _).comp hd
  have hP (n : ℕ) : P n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => H.factor_ne_zero i
  filter_upwards [hi.eventually (Ioi_mem_nhds (neg_lt_zero.mpr Real.pi_pos)),
    hi.eventually (Iio_mem_nhds Real.pi_pos)] with n h₁ h₂
  have he : exp (d n) = f n := by
    unfold d
    rw [exp_sub, exp_log (div_ne_zero (hP _) H.ne_zero),
      exp_log (div_ne_zero (hP _) H.ne_zero)]
    rw [show P (n+1) = P n * f n from prod_range_succ _ _]
    have hn := hP n
    have hz := H.ne_zero
    field_simp
  rw [← he]
  exact log_exp h₁ (le_of_lt h₂)

/-- The principal logarithms converge in natural order. The sum is a
logarithm of the limiting product, possibly on a different branch. -/
theorem HasOrderedProduct.exists_tendsto_log (H : HasOrderedProduct f z) :
    ∃ w : ℂ, Tendsto (fun N => ∑ n ∈ range N, log (f n)) atTop (𝓝 w) ∧ exp w = z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H.eventually_log_ratio
  let P (n : ℕ) := log ((∏ i ∈ range n, f i) / z)
  let S (n : ℕ) := ∑ i ∈ range n, log (f i)
  let w := S N - P N
  have hs : Tendsto S atTop (𝓝 w) := by
    have ht : Tendsto (fun n => w + P n) atTop (𝓝 w) := by
      simpa only [add_zero] using (tendsto_log_normalized H).const_add w
    refine ht.congr' (eventually_atTop.mpr ⟨N, ?_⟩)
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact sub_add_cancel _ _
    | succ n hn ih =>
      have he : S (n+1) = S n + log (f n) := sum_range_succ _ _
      have hd : log (f n) = P (n+1) - P n := hN n hn
      rw [he, ← ih, hd]
      ring
  exact ⟨w,hs,tendsto_nhds_unique (hasOrderedProduct_of_tendsto_log H.factor_ne_zero hs).tendsto
    H.tendsto⟩

/-- The ordered complex product converges to z precisely when all factors
are nonzero and the ordered log series converges to a logarithm of z. -/
theorem hasOrderedProduct_iff :
    HasOrderedProduct f z ↔ (∀ n, f n ≠ 0) ∧
      ∃ w : ℂ, Tendsto (fun N => ∑ n ∈ range N, log (f n)) atTop (𝓝 w) ∧ exp w = z := by
  refine ⟨fun H => ⟨H.factor_ne_zero,H.exists_tendsto_log⟩, ?_⟩
  rintro ⟨hf,w,hw,rfl⟩
  exact hasOrderedProduct_of_tendsto_log hf hw

end AnalyticNumberTheory.AnalyticTools.Gamma

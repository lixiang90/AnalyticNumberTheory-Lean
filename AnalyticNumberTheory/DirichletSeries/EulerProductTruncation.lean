import AnalyticNumberTheory.DirichletSeries.UniformEulerProducts
import AnalyticNumberTheory.DirichletSeries.Convergence

/-! # The smooth-number expansion and the error from cutting off the Euler product -/

noncomputable section
open Complex Filter Set Nat
open scoped Topology LSeries.notation
namespace AnalyticNumberTheory.DirichletSeries

/-- Product of the full local series over the primes at most N. -/
def eulerProductThrough (f : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (N+1).primesBelow, ∑' k : ℕ, LSeries.term f s (p^k)

variable {a : ArithmeticFunction ℂ} {s₀ s : ℂ}

/-- For arithmetic functions, the Dirichlet weight respects products
of coprime integers at every complex argument. -/
theorem term_mul_of_isMultiplicative (ha : a.IsMultiplicative) (s : ℂ)
    {m n : ℕ} (h : m.Coprime n) :
    LSeries.term ↗a s (m*n) = LSeries.term ↗a s m * LSeries.term ↗a s n := by
  have h₀ : (fun k => a k) 0 = 0 := ArithmeticFunction.map_zero
  rw [LSeries.term_def₀ h₀,LSeries.term_def₀ h₀,LSeries.term_def₀ h₀,
    ha.2 h,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  ring

/-- A finite Euler product is the full sum over positive integers having
no prime factor greater than N. It can include integers greater than N. -/
theorem eulerProductThrough_eq_smoothSum (ha : a.IsMultiplicative) (hs : LSeriesSummable ↗a s)
    (N : ℕ) : eulerProductThrough ↗a N s =
      ∑' m : (N+1).smoothNumbers, LSeries.term ↗a s m :=
  EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers (f := LSeries.term ↗a s)
    (by simp [ha.1]) (fun h => term_mul_of_isMultiplicative ha s h)
    (summable_norm_iff.mpr hs) _

private theorem prefix_eq (f : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), LSeries.term f s n = dirichletPartialSum f s N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih,dirichletPartialSum_succ]

private theorem smooth_prefix (f : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), (N+1).smoothNumbers.indicator (LSeries.term f s) n =
      dirichletPartialSum f s N := by
  rw [← prefix_eq]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases h : n = 0
  · simp [h,Set.indicator]
  · exact Set.indicator_of_mem (Nat.mem_smoothNumbers'.mpr
      (fun p _ hp => (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hp).trans_lt
        (Finset.mem_range.mp hn))) _

private theorem norm_split_tsum_le {f : ℕ → ℂ} (hf : Summable f) (S : Set ℕ) (M : ℕ) :
    ‖(∑' n, f (n+M)) - ∑' n, S.indicator f (n+M)‖ +
      ‖∑' n, S.indicator f (n+M)‖ ≤ ∑' n, ‖f (n+M)‖ := by
  have h₁ := (summable_nat_add_iff M).mpr hf
  have h₂ := (summable_nat_add_iff M).mpr (hf.indicator S)
  rw [← h₁.tsum_sub h₂]
  refine (add_le_add (norm_tsum_le_tsum_norm (h₁.sub h₂).norm)
    (norm_tsum_le_tsum_norm h₂.norm)).trans_eq ?_
  rw [← (h₁.sub h₂).norm.tsum_add h₂.norm]
  apply tsum_congr
  intro n
  by_cases h : n+M ∈ S <;> simp [Set.indicator,h]

/-- The two errors share one tail bound: the terms beyond N split disjointly
into those represented in the finite Euler product and those omitted from it. -/
theorem norm_eulerProductThrough_errors_le (ha : a.IsMultiplicative)
    (hs : LSeriesSummable ↗a s) (N : ℕ) :
    ‖LSeries ↗a s - eulerProductThrough ↗a N s‖ +
      ‖eulerProductThrough ↗a N s - dirichletPartialSum ↗a s N‖ ≤
      ∑' n : ℕ, ‖LSeries.term ↗a s (n+(N+1))‖ := by
  have hu : Summable (LSeries.term ↗a s) := hs
  have hv := hu.indicator (N+1).smoothNumbers
  rw [eulerProductThrough_eq_smoothSum ha hs,tsum_subtype,LSeries,
    ← hu.sum_add_tsum_nat_add (N+1),← hv.sum_add_tsum_nat_add (N+1),prefix_eq,smooth_prefix,
    add_sub_add_left_eq_sub,add_sub_cancel_left]
  exact norm_split_tsum_le hu _ _

/-- On the entire right half-plane the two errors are bounded together by
a single tail computed on the left edge. -/
theorem norm_eulerProductThrough_errors_le_of_re_le (ha : a.IsMultiplicative)
    (hs : LSeriesSummable ↗a s₀) (ht : s₀.re ≤ s.re) (N : ℕ) :
    ‖LSeries ↗a s - eulerProductThrough ↗a N s‖ +
      ‖eulerProductThrough ↗a N s - dirichletPartialSum ↗a s N‖ ≤
      ∑' n : ℕ, ‖LSeries.term ↗a s₀ (n+(N+1))‖ := by
  have hu := hs.of_re_le_re ht
  refine (norm_eulerProductThrough_errors_le ha hu N).trans ?_
  exact ((summable_nat_add_iff (N+1)).mpr (summable_norm_iff.mpr hu)).tsum_le_tsum
    (fun _ => LSeries.norm_term_le_of_re_le_re _ ht _)
    ((summable_nat_add_iff (N+1)).mpr (summable_norm_iff.mpr hs))

/-- The naturally ordered finite Euler products converge uniformly on the
closed right half-plane through any point of absolute convergence. -/
theorem tendstoUniformlyOn_eulerProductThrough (ha : a.IsMultiplicative)
    (hs : LSeriesSummable ↗a s₀) :
    TendstoUniformlyOn (eulerProductThrough ↗a) (LSeries ↗a) atTop {s : ℂ | s₀.re ≤ s.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (tendsto_sum_nat_add (fun n => ‖LSeries.term ↗a s₀ n‖)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with N hN
  intro s ht
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (norm_eulerProductThrough_errors_le_of_re_le ha hs ht N)) hN

end AnalyticNumberTheory.DirichletSeries

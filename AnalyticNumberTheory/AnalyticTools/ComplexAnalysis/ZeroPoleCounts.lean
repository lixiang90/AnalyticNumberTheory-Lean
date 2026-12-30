import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DiskDivisorCount

/-! # Separating zeros, poles and the signed disk count -/

noncomputable section
open MeasureTheory Set Metric MeromorphicOn
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The pole count of f includes multiplicities and is the zero count of its reciprocal. -/
def poleCount (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℕ := zeroCount f⁻¹ c r

/-- Finite sum representation of a divisor count, using the same support for all weights. -/
theorem weightedDivisorCount_eq_sum {w : ℤ → ℝ} (hw : w 0 = 0) (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    weightedDivisorCount w f c r =
      ∑ z ∈ diskDivisorSupport f c r, w (divisor f (closedBall c r) z) := by
  unfold weightedDivisorCount
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  rw [Finset.mem_coe, mem_diskDivisorSupport]
  intro h
  exact hz (by simp [h,hw])

/-- At radius zero only the order at the center contributes. -/
theorem weightedDivisorCount_zero {w : ℤ → ℝ} (hw : w 0 = 0) {f : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f c) :
    weightedDivisorCount w f c 0 = w (meromorphicOrderAt f c).untop₀ := by
  classical
  have h : MeromorphicOn f (closedBall c 0) := by
    intro z hz
    rw [show z = c by simpa using hz]
    exact hf
  unfold weightedDivisorCount
  rw [finsum_eq_sum_of_support_subset _ (s := {c}), Finset.sum_singleton,
    h.divisor_apply (mem_closedBall_self le_rfl)]
  intro z hz
  simp only [Finset.mem_coe, Finset.mem_singleton]
  by_contra hne
  have hz' : z ∉ closedBall c 0 := by simpa using hne
  have h0 : divisor f (closedBall c 0) z = 0 := by
    by_contra hne'
    exact hz' ((divisor f (closedBall c 0)).supportWithinDomain hne')
  exact hz ((congrArg w h0).trans hw)

/-- The positive part of the divisor agrees with the existing natural-valued zero count. -/
theorem zeroCount_eq_weighted (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (zeroCount f c r : ℝ) = weightedDivisorCount (fun n => (n.toNat:ℝ)) f c r := by
  rw [weightedDivisorCount_eq_sum (by simp), zeroCount,
    finsum_eq_sum_of_support_subset _ (s := diskDivisorSupport f c r)]
  · push_cast
    rfl
  · intro z hz
    rw [Finset.mem_coe, mem_diskDivisorSupport]
    intro h
    exact hz (by simp [h])

/-- The negative part of the divisor counts poles with positive multiplicities. -/
theorem poleCount_eq_weighted (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (poleCount f c r : ℝ) = weightedDivisorCount (fun n => ((-n).toNat:ℝ)) f c r := by
  rw [poleCount, zeroCount_eq_weighted, weightedDivisorCount, weightedDivisorCount,
    MeromorphicOn.divisor_inv]
  rfl

/-- The signed divisor sum counts zeros positively and poles negatively. -/
theorem zeroCount_sub_poleCount (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (zeroCount f c r : ℝ) - poleCount f c r = weightedDivisorCount (fun n => (n:ℝ)) f c r := by
  rw [zeroCount_eq_weighted, poleCount_eq_weighted, weightedDivisorCount_eq_sum (by simp),
    weightedDivisorCount_eq_sum (by simp), weightedDivisorCount_eq_sum (by simp),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact_mod_cast Int.toNat_sub_toNat_neg (divisor f (closedBall c r) z)

/-- Holomorphy rules out every pole, even if the disk contains zeros. -/
theorem poleCount_eq_zero_of_analytic {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) : poleCount f c r = 0 := by
  have h : (poleCount f c r : ℝ) = 0 := by
    rw [poleCount_eq_weighted, weightedDivisorCount_eq_sum (by simp)]
    exact Finset.sum_eq_zero fun z _ => by
      have hn : 0 ≤ divisor f (closedBall c r) z := hf.divisor_nonneg z
      simp [hn]
  exact_mod_cast h

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

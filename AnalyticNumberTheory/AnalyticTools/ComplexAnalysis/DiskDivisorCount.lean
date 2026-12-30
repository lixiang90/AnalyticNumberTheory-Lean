import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.Jensen
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RadialCounting

/-! # Weighted disk counts and radial integration of a meromorphic divisor -/

noncomputable section
open MeasureTheory Set Metric MeromorphicOn
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The finite support of the divisor on a fixed closed disk. -/
def diskDivisorSupport (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : Finset ℂ :=
  ((divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)).toFinset

/-- A point of the supporting finset has nonzero order in the divisor. -/
@[simp] theorem mem_diskDivisorSupport {f : ℂ → ℂ} {c z : ℂ} {R : ℝ} :
    z ∈ diskDivisorSupport f c R ↔ divisor f (closedBall c R) z ≠ 0 := by
  simp [diskDivisorSupport, Function.mem_support]

/-- Every supporting radius lies in the interval of integration. -/
theorem norm_mem_of_mem_diskDivisorSupport {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hz : z ∈ diskDivisorSupport f c R) : ‖c-z‖ ∈ Icc 0 R := by
  have hm : z ∈ closedBall c R :=
    (divisor f (closedBall c R)).supportWithinDomain (mem_diskDivisorSupport.mp hz)
  exact ⟨norm_nonneg _, by rw [norm_sub_rev, ← dist_eq_norm]; exact hm⟩

/-- Apply a real weight to each integer order in the disk. The useful
weights vanish at zero, for example the positive and negative parts. -/
def weightedDivisorCount (w : ℤ → ℝ) (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ z, w (divisor f (closedBall c r) z)

/-- A single outer disk supplies all the points needed at every smaller radius. -/
theorem weightedDivisorCount_eq_radialCount {w : ℤ → ℝ} (hw : w 0 = 0)
    {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hf : MeromorphicOn f (closedBall c R)) (hr : r ≤ R) :
    weightedDivisorCount w f c r = radialCount (diskDivisorSupport f c R)
      (fun z => ‖c-z‖) (fun z => w (divisor f (closedBall c R) z)) r := by
  have hsub := closedBall_subset_closedBall (x := c) hr
  have he (z : ℂ) : w (divisor f (closedBall c r) z) =
      if ‖c-z‖ ≤ r then w (divisor f (closedBall c R) z) else 0 := by
    have hmem : ‖c-z‖ ≤ r ↔ z ∈ closedBall c r := by
      rw [norm_sub_rev, ← dist_eq_norm, mem_closedBall]
    split_ifs with hz
    · have hf' : MeromorphicOn f (closedBall c r) := fun z hz => hf z (hsub hz)
      rw [hf'.divisor_apply (hmem.mp hz), hf.divisor_apply (hsub (hmem.mp hz))]
    · simp [mt hmem.mpr hz,hw]
  unfold weightedDivisorCount radialCount
  rw [finsum_eq_sum_of_support_subset _ (s := diskDivisorSupport f c R)]
  · exact Finset.sum_congr rfl (fun z _ => he z)
  · intro z hz
    rw [Finset.mem_coe, mem_diskDivisorSupport]
    intro h
    exact hz (by simp [he z,h,hw])

/-- The radial integral of any weighted divisor count after removing the center.
Both the count and the logarithmic sum use closed disks, including boundary points. -/
theorem weightedDivisorCount_integral {w : ℤ → ℝ} (hw : w 0 = 0)
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : MeromorphicOn f (closedBall c R)) (hR : 0 ≤ R) :
    IntegrableOn (fun t => (weightedDivisorCount w f c t - weightedDivisorCount w f c 0)/t)
      (Ioc 0 R) ∧
    (∫ t in Ioc (0:ℝ) R, (weightedDivisorCount w f c t - weightedDivisorCount w f c 0)/t) =
      ∑ᶠ z, w (divisor f (closedBall c R) z) * Real.log (R/‖c-z‖) := by
  let S := diskDivisorSupport f c R
  let d := fun z => ‖c-z‖
  let u := fun z => w (divisor f (closedBall c R) z)
  obtain ⟨hi,he⟩ := radialCount_integral S d u
    (R := R) (fun _ hz => norm_mem_of_mem_diskDivisorSupport hz)
  have heq : EqOn (fun t => (weightedDivisorCount w f c t - weightedDivisorCount w f c 0)/t)
      (fun t => (radialCount S d u t - radialCount S d u 0)/t) (Ioc 0 R) := by
    intro t ht
    dsimp only
    rw [weightedDivisorCount_eq_radialCount hw hf ht.2, weightedDivisorCount_eq_radialCount hw hf hR]
  constructor
  · exact (show Integrable _ _ from hi).congr ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => (heq ht).symm)
  · rw [setIntegral_congr_fun measurableSet_Ioc heq, he,
      finsum_eq_sum_of_support_subset _ (s := S)]
    · intro z hz
      rw [Finset.mem_coe, show S = diskDivisorSupport f c R from rfl, mem_diskDivisorSupport]
      intro h
      exact hz (by simp [h,hw])

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

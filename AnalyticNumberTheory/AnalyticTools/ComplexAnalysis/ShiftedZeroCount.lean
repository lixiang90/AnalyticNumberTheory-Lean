import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.Jensen

/-! # Comparison of zero counts with different centers -/

noncomputable section
open Metric MeromorphicOn Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Inclusion of closed disks preserves the inequality of the zero counts, with
multiplicities and with no nonvanishing hypothesis at the two centers. -/
theorem zeroCount_le_of_closedBall_subset {f : ℂ → ℂ} {c d : ℂ} {r R : ℝ}
    (h : closedBall c r ⊆ closedBall d R) (hf : AnalyticOnNhd ℂ f (closedBall d R)) :
    zeroCount f c r ≤ zeroCount f d R := by
  have hfin (a : ℂ) (t : ℝ) :
      Function.HasFiniteSupport (fun z => (MeromorphicOn.divisor f (closedBall a t) z).toNat) :=
    ((MeromorphicOn.divisor f (closedBall a t)).finiteSupport (isCompact_closedBall a t)).subset
      (Function.support_comp_subset (g := Int.toNat) rfl _)
  apply finsum_le_finsum (hfin c r) (hfin d R)
  intro z
  dsimp only
  by_cases hz : z ∈ closedBall c r
  · have hi : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono h
    rw [hi.divisor_apply hz,hf.divisor_apply (h hz)]
  · simp [hz]

/-- Jensen's counting bound with a separate nonzero base point d. The disk being
counted may have a zero at its own center, and may touch the intermediate circle. -/
theorem shifted_zeroCount_le {f : ℂ → ℂ} {c d : ℂ} {r s R M : ℝ}
    (hsub : r + dist c d ≤ s) (hs : 0 < s) (hsR : s < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall d R)) (hd : f d ≠ 0)
    (hb : ∀ z ∈ sphere d R, ‖f z‖ ≤ M) :
    (zeroCount f c r : ℝ) ≤ (Real.log M - Real.log ‖f d‖) / Real.log (R/s) :=
  (Nat.cast_le.mpr (zeroCount_le_of_closedBall_subset (closedBall_subset_closedBall' hsub)
    (hf.mono (closedBall_subset_closedBall hsR.le)))).trans
      (zeroCount_le_sub_log_div_log hs hsR hM hf hd hb)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

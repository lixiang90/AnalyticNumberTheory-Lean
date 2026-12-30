import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripGaussian

/-! # Explicit Phragmén–Lindelöf interpolation with a conductor on a half-strip -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b T α β Q D A B c : ℝ} {f : ℂ → E} {s : ℂ}

/-- Bounds on all three edges of a closed half-strip, with the exponent interpolated
along the bottom edge. The same constant D is used on each edge. -/
def HasHalfStripBoundaryBound (f : ℂ → E) (a b T α β Q D : ℝ) : Prop :=
  ∀ z ∈ upperHalfStripClosed a b T, z.re = a ∨ z.re = b ∨ z.im = T →
    ‖f z‖ ≤ D * (Q*z.im) ^ linearInterp a b α β z.re

/-- Explicit scaled interpolation from the three edges. The growth constants in
the open half-strip disappear completely from the final estimate. -/
theorem phragmen_lindelof_upper_half_strip_scaled (hab : a < b) (hT : 1 ≤ T)
    (hQ : 0 < Q) (hD : 0 ≤ D) (hf : DiffContOnCl ℂ f (upperHalfStripOpen a b T))
    (hA : 0 ≤ A) (hc : c < Real.pi / (b-a))
    (hg : ∀ z ∈ upperHalfStripOpen a b T, ‖f z‖ ≤ A * Real.exp (B * Real.exp (c*z.im)))
    (he : HasHalfStripBoundaryBound f a b T α β Q D) (hs : s ∈ upperHalfStripClosed a b T) :
    ‖f s‖ ≤ (D * Real.exp ((b-a)^2 + (max |α| |β|)^2 / 4)) *
      (Q*s.im) ^ linearInterp a b α β s.re := by
  let W := halfStripGaussian a b α β Q s
  let g := fun z => W z • f z
  let H := Real.exp ((b-a)^2 + max |α| |β| * |Real.log (Q*s.im)|)
  let M := D * Real.exp ((b-a)^2 + (max |α| |β|)^2 / 4)
  have hH : 0 < H := Real.exp_pos _
  have hsx : s.re ∈ Icc a b := ⟨hs.1,hs.2.1⟩
  have hst := hT.trans hs.2.2
  have hdW : Differentiable ℂ W := differentiable_halfStripGaussian a b α β Q s
  have hreg : DiffContOnCl ℂ g (upperHalfStripOpen a b T) :=
    ⟨hdW.differentiableOn.smul hf.differentiableOn,
      hdW.continuous.continuousOn.smul hf.continuousOn⟩
  have hg' (z : ℂ) (hz : z ∈ upperHalfStripOpen a b T) :
      ‖g z‖ ≤ H*A * Real.exp (B * Real.exp (c*z.im)) := by
    rw [show g z = W z • f z from rfl, norm_smul, mul_assoc H]
    exact mul_le_mul (norm_halfStripGaussian_le α β Q hab hsx ⟨hz.1.le,hz.2.1.le⟩)
      (hg z hz) (norm_nonneg _) hH.le
  have hed (z : ℂ) (hz : z ∈ upperHalfStripClosed a b T)
      (h : z.re = a ∨ z.re = b ∨ z.im = T) : ‖g z‖ ≤ M := by
    calc
      ‖g z‖ = ‖W z‖ * ‖f z‖ := norm_smul _ _
      _ ≤ ‖W z‖ * (D * (Q*z.im) ^ linearInterp a b α β z.re) :=
        mul_le_mul_of_nonneg_left (he z hz h) (norm_nonneg _)
      _ = D * (‖W z‖ * (Q*z.im) ^ linearInterp a b α β z.re) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left (norm_halfStripGaussian_mul_rpow_le α β hab hQ
        hsx hst ⟨hz.1,hz.2.1⟩ (hT.trans hz.2.2)) hD
  have h := phragmen_lindelof_upper_half_strip (M := M) hab hreg (mul_nonneg hH.le hA)
    hc hg' (fun t ht => hed _ (by simp [upperHalfStripClosed,hab.le,ht]) (by simp))
    (fun t ht => hed _ (by simp [upperHalfStripClosed,hab.le,ht]) (by simp))
    (fun x hx => hed _ (by simp [upperHalfStripClosed,hx.1,hx.2]) (by simp)) hs
  change ‖halfStripGaussian a b α β Q s s • f s‖ ≤ M at h
  have ht := zero_lt_one.trans_le hst
  rw [norm_smul, norm_halfStripGaussian_self a b α β hQ ht, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hQ ht) _)).mp h

omit [NormedSpace ℂ E] in
/-- Combine separate estimates on the two vertical sides and the bottom edge. -/
theorem HasHalfStripBoundaryBound.of_edges (hab : a < b)
    (hl : ∀ t : ℝ, T ≤ t → ‖f ((a:ℂ)+t*I)‖ ≤ D * (Q*t)^α)
    (hr : ∀ t : ℝ, T ≤ t → ‖f ((b:ℂ)+t*I)‖ ≤ D * (Q*t)^β)
    (hb : ∀ σ ∈ Icc a b, ‖f ((σ:ℂ)+T*I)‖ ≤ D * (Q*T)^linearInterp a b α β σ) :
    HasHalfStripBoundaryBound f a b T α β Q D := by
  intro z hz he
  rcases he with h|h|h
  · rw [h, linearInterp_left hab.ne]
    simpa only [← h, re_add_im] using hl z.im hz.2.2
  · rw [h, linearInterp_right hab.ne]
    simpa only [← h, re_add_im] using hr z.im hz.2.2
  · rw [h]
    simpa only [← h, re_add_im] using hb z.re ⟨hz.1,hz.2.1⟩

/-- A single exponential growth bound suffices. Its rate and constant may depend
arbitrarily on the particular function being estimated. -/
theorem phragmen_lindelof_half_strip_of_exp (hab : a < b) (hT : 1 ≤ T)
    (hQ : 0 < Q) (hD : 0 ≤ D) (hf : DiffContOnCl ℂ f (upperHalfStripOpen a b T))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ z ∈ upperHalfStripOpen a b T, ‖f z‖ ≤ A * Real.exp (B*z.im))
    (he : HasHalfStripBoundaryBound f a b T α β Q D) (hs : s ∈ upperHalfStripClosed a b T) :
    ‖f s‖ ≤ (D * Real.exp ((b-a)^2 + (max |α| |β|)^2 / 4)) *
      (Q*s.im) ^ linearInterp a b α β s.re := by
  let c := Real.pi / (b-a) / 2
  have hp := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hc : 0 < c := half_pos hp
  refine phragmen_lindelof_upper_half_strip_scaled (B := B/c) hab hT hQ hD hf hA
    (half_lt_self hp) (fun z hz => (hg _ hz).trans ?_) he hs
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Real.exp_le_exp]
  calc
    B*z.im = B/c * (c*z.im) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ B/c * Real.exp (c*z.im) := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (div_nonneg hB hc.le)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

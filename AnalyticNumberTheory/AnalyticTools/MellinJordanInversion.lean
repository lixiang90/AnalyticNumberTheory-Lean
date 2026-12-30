import AnalyticNumberTheory.AnalyticTools.ComplexFourierInversion
import AnalyticNumberTheory.AnalyticTools.AbsoluteVerticalInversion

/-! # The Jordan midpoint for a truncated inverse Mellin integral -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools

/-- The change of variable u = −log x interchanges the left and right
limits. The weight in logarithmic coordinates is continuous and positive. -/
theorem mellinLogPullback_tendsto_sides {f : ℝ → ℂ} {x : ℝ} {L R : ℂ} (σ : ℝ)
    (hx : 0 < x) (hl : Tendsto f (𝓝[<] x) (𝓝 L)) (hr : Tendsto f (𝓝[>] x) (𝓝 R)) :
    Tendsto (mellinLogPullback σ f) (𝓝[<] (-Real.log x))
      (𝓝 (Real.exp (-σ * (-Real.log x)) • R)) ∧
    Tendsto (mellinLogPullback σ f) (𝓝[>] (-Real.log x))
      (𝓝 (Real.exp (-σ * (-Real.log x)) • L)) := by
  let P (u : ℝ) := Real.exp (-u)
  let W (u : ℝ) := Real.exp (-σ*u)
  let z := -Real.log x
  have hPx : P z = x := by simp [P,z,Real.exp_log hx]
  have hanti : StrictAnti P := fun u v huv => Real.exp_lt_exp.mpr (neg_lt_neg huv)
  have hc : Continuous P := by dsimp [P]; fun_prop
  have hw : Continuous W := by dsimp [W]; fun_prop
  have hrevL : Tendsto P (𝓝[<] z) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hPx ▸ (hc.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < z)
    change x < P u
    rw [← hPx]
    exact hanti hu
  have hrevR : Tendsto P (𝓝[>] z) (𝓝[<] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hPx ▸ (hc.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
    change P u < x
    rw [← hPx]
    exact hanti hu
  exact ⟨((hw.tendsto z).mono_left nhdsWithin_le_nhds).smul (hr.comp hrevL),
    ((hw.tendsto z).mono_left nhdsWithin_le_nhds).smul (hl.comp hrevR)⟩

/-- At a positive point of locally bounded variation, the symmetric inverse
Mellin integral recovers the average of the two one-sided limits on every
line of absolute Mellin convergence. -/
theorem complex_mellin_jordan_inversion {f : ℝ → ℂ} {a x b σ : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b)
    (hv : BoundedVariationOn f (Icc a b)) (hf : MellinConvergent f (σ : ℂ)) :
    Tendsto (truncatedMellinInverse (mellin f) σ x) atTop
      (𝓝 ((leftLim f x + rightLim f x) / 2)) := by
  let P (u : ℝ) := Real.exp (-u)
  let W (u : ℝ) := Real.exp (-σ*u)
  let z := -Real.log x
  let A := -Real.log b
  let B := -Real.log a
  let g (u : ℝ) := W u • f (P u)
  have hx : 0 < x := ha.trans hax
  have hb : 0 < b := hx.trans hxb
  have hPa : P B = a := by simp [P,B,Real.exp_log ha]
  have hPb : P A = b := by simp [P,A,Real.exp_log hb]
  have hanti : StrictAnti P := fun u v huv => Real.exp_lt_exp.mpr (neg_lt_neg huv)
  have hAz : A < z := neg_lt_neg (Real.log_lt_log hx hxb)
  have hzB : z < B := neg_lt_neg (Real.log_lt_log ha hax)
  have hcomp : BoundedVariationOn (fun u : ℝ => f (P u)) (Icc A B) := by
    apply ne_top_of_le_ne_top hv
    apply eVariationOn.comp_le_of_antitoneOn f P (hanti.antitone.antitoneOn _)
    intro u hu
    rw [← hPa, ← hPb]
    exact ⟨hanti.antitone hu.2, hanti.antitone hu.1⟩
  have hvar : BoundedVariationOn g (Icc A B) := (boundedVariationOn_exp_mul (-σ) A B).smul hcomp
  have hg : Integrable g := integrable_mellinLogPullback hf
  have hmem := Icc_mem_nhds hax hxb
  obtain ⟨l, hl⟩ := hv.exists_tendsto_left x
  obtain ⟨r, hr⟩ := hv.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)] at hl hr
  obtain ⟨hleft,hright⟩ := mellinLogPullback_tendsto_sides σ hx hl hr
  have hL : leftLim g z = W z • rightLim f x := by
    rw [rightLim_eq_of_tendsto hr]
    exact leftLim_eq_of_tendsto hleft
  have hR : rightLim g z = W z • leftLim f x := by
    rw [leftLim_eq_of_tendsto hl]
    exact rightLim_eq_of_tendsto hright
  have H := complex_fourier_jordan_inversion hg hAz hzB hvar
  rw [hL, hR] at H
  have hT : Tendsto (fun T : ℝ => T / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have Hlim := (H.comp hT).const_mul (Real.exp (-σ*Real.log x) : ℂ)
  have hwz : (Real.exp (-σ*Real.log x) : ℂ) * (W z : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    dsimp only [W,z]
    rw [← Real.exp_add, show -σ*Real.log x + -σ*(-Real.log x) = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hmid : (Real.exp (-σ*Real.log x) : ℂ) *
      ((W z • rightLim f x + W z • leftLim f x) / 2) =
      (leftLim f x + rightLim f x) / 2 := by
    simp only [Complex.real_smul]
    rw [← mul_add, ← mul_div_assoc, ← mul_assoc, hwz, one_mul, add_comm]
  rw [hmid] at Hlim
  apply Hlim.congr
  intro T
  rw [truncatedMellinInverse_eq_fourier _ _ hx]
  rfl

/-- When the Mellin transform is also integrable in height, the full
vertical inverse integral equals the midpoint of the original function. -/
theorem mellinInv_eq_midpoint {f : ℝ → ℂ} {a x b σ : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b)
    (hv : BoundedVariationOn f (Icc a b)) (hf : MellinConvergent f (σ : ℂ))
    (hF : Integrable (fun t : ℝ => mellin f ((σ:ℂ)+t*I))) :
    mellinInv σ (mellin f) x = (leftLim f x + rightLim f x) / 2 :=
  tendsto_nhds_unique (tendsto_truncatedMellinInverse (ha.trans hax) hF)
    (complex_mellin_jordan_inversion ha hax hxb hv hf)

/-- At a positive point of locally bounded variation, the symmetric inverse
Mellin integral recovers the average of the two one-sided limits on every
line of absolute Mellin convergence. -/
theorem mellin_jordan_inversion {f : ℝ → ℝ} {a x b σ : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b)
    (hv : BoundedVariationOn f (Icc a b)) (hf : MellinConvergent (fun t : ℝ => (f t : ℂ)) (σ : ℂ)) :
    Tendsto (truncatedMellinInverse (mellin (fun t : ℝ => (f t : ℂ))) σ x) atTop
      (𝓝 ((((leftLim f x : ℝ) : ℂ) + ((rightLim f x : ℝ) : ℂ)) / 2)) := by
  have h := complex_mellin_jordan_inversion ha hax hxb
    (Complex.ofRealCLM.lipschitzWith.comp_boundedVariationOn hv) hf
  have hm : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
  obtain ⟨L,hL⟩ := hv.exists_tendsto_left x
  obtain ⟨R,hR⟩ := hv.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)] at hL hR
  rw [leftLim_eq_of_tendsto hL,rightLim_eq_of_tendsto hR]
  have hl : leftLim (Complex.ofRealCLM ∘ f) x = (L:ℂ) :=
    leftLim_eq_of_tendsto ((Complex.ofRealCLM.continuous.tendsto L).comp hL)
  have hr : rightLim (Complex.ofRealCLM ∘ f) x = (R:ℂ) :=
    rightLim_eq_of_tendsto ((Complex.ofRealCLM.continuous.tendsto R).comp hR)
  rw [hl,hr] at h
  exact h

end AnalyticNumberTheory.AnalyticTools

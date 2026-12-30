import AnalyticNumberTheory.AnalyticTools.ComplexFourierInversion
import AnalyticNumberTheory.AnalyticTools.AbsoluteVerticalInversion
import AnalyticNumberTheory.AnalyticTools.FourierBromwich

/-! # Bromwich inversion at a jump of a complex function -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- Damping and setting a function to zero on the nonpositive half-line
preserve bounded variation on compact intervals. The jump at 0 is allowed. -/
theorem boundedVariationOn_laplaceDamped {f : ℝ → ℂ} {a b : ℝ} (σ : ℝ)
    (hv : BoundedVariationOn f (Icc a b)) :
    BoundedVariationOn (laplaceDamped σ f) (Icc a b) := by
  let χ := fun t : ℝ => if 0 < t then (1:ℝ) else 0
  have hχ : Monotone χ := by
    intro u v huv
    by_cases hu : 0 < u
    · simp [χ,hu,hu.trans_le huv]
    · by_cases hv : 0 < v <;> simp [χ,hu,hv]
  have hvar := (hχ.monotoneOn (Icc a b)).boundedVariationOn (C := 1) (by
    intro u hu
    simp only [χ]
    split <;> norm_num)
  have he : laplaceDamped σ f = χ • ((fun u : ℝ => Real.exp (-σ*u)) • f) := by
    funext u
    by_cases hu : 0 < u
    · simp [laplaceDamped,χ,hu,Complex.real_smul]
    · simp [laplaceDamped,χ,hu]
  rw [he]
  exact hvar.smul ((boundedVariationOn_exp_mul _ _ _).smul hv)

/-- On any vertical line of absolute convergence, the finite Bromwich
integrals converge to the midpoint of the damped zero extension multiplied
by the inverse exponential weight. -/
theorem truncatedBromwich_tendsto_damped_midpoint {f : ℝ → ℂ} {a x b σ : ℝ}
    (hax : a < x) (hxb : x < b) (hv : BoundedVariationOn (laplaceDamped σ f) (Icc a b))
    (hf : Integrable (laplaceDamped σ f)) :
    Tendsto (truncatedBromwich (laplaceTransform f) σ x) atTop
      (𝓝 (Complex.exp ((σ:ℂ)*x) *
        ((leftLim (laplaceDamped σ f) x + rightLim (laplaceDamped σ f) x) / 2))) := by
  have hT : Tendsto (fun T : ℝ => T/(2*Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h := (complex_fourier_jordan_inversion hf hax hxb hv).comp hT
  exact (h.const_mul (Complex.exp ((σ:ℂ)*x))).congr fun T =>
    (truncatedBromwich_eq_fourier f σ x T).symm

/-- Along a filter approaching x from positive arguments, the damped
zero extension has the original limit multiplied by the damping factor. -/
theorem tendsto_laplaceDamped_of_pos {f : ℝ → ℂ} {x σ : ℝ} {L : ℂ} {l : Filter ℝ}
    (hl : Tendsto f l (𝓝 L)) (hx : Tendsto id l (𝓝 x)) (hp : ∀ᶠ t in l, 0 < t) :
    Tendsto (laplaceDamped σ f) l (𝓝 (Complex.exp (-(σ:ℂ)*x)*L)) := by
  have h : Continuous (fun t : ℝ => Complex.exp (-(σ:ℂ)*t)) := by fun_prop
  apply (((h.tendsto x).comp hx).mul hl).congr'
  filter_upwards [hp] with t ht
  simp [laplaceDamped,ht]

/-- For x > 0 the Bromwich integral at a jump of a complex function
recovers the average of the two one-sided limits. -/
theorem complex_laplace_jordan_inversion {f : ℝ → ℂ} {a x b σ : ℝ} (hx : 0 < x)
    (hax : a < x) (hxb : x < b) (hv : BoundedVariationOn f (Icc a b))
    (hf : Integrable (laplaceDamped σ f)) :
    Tendsto (truncatedBromwich (laplaceTransform f) σ x) atTop
      (𝓝 ((leftLim f x + rightLim f x)/2)) := by
  have h := truncatedBromwich_tendsto_damped_midpoint hax hxb
    (boundedVariationOn_laplaceDamped σ hv) hf
  have hm := Icc_mem_nhds hax hxb
  obtain ⟨L,hL⟩ := hv.exists_tendsto_left x
  obtain ⟨R,hR⟩ := hv.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)] at hL hR
  have h₁ := tendsto_laplaceDamped_of_pos (σ := σ) hL (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx))
  have h₂ := tendsto_laplaceDamped_of_pos (σ := σ) hR (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx))
  rw [leftLim_eq_of_tendsto hL,rightLim_eq_of_tendsto hR]
  rw [leftLim_eq_of_tendsto h₁,rightLim_eq_of_tendsto h₂,← mul_add,← mul_div_assoc,
    ← mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul] at h
  exact h

/-- At the origin the negative side of the zero extension contributes
zero. Only bounded variation on a right neighborhood is needed. -/
theorem complex_laplace_jordan_inversion_zero {f : ℝ → ℂ} {b σ : ℝ} (hb : 0 < b)
    (hv : BoundedVariationOn f (Icc 0 b)) (hf : Integrable (laplaceDamped σ f)) :
    Tendsto (truncatedBromwich (laplaceTransform f) σ 0) atTop (𝓝 (rightLim f 0 / 2)) := by
  let g := fun t : ℝ => f (max 0 t)
  have hvg : BoundedVariationOn g (Icc (-b) b) := by
    apply ne_top_of_le_ne_top hv
    apply eVariationOn.comp_le_of_monotoneOn f (fun t : ℝ => max 0 t)
      (fun _ _ _ _ h => max_le_max le_rfl h)
    exact fun t ht => ⟨le_max_left _ _,max_le hb.le ht.2⟩
  have he : laplaceDamped σ g = laplaceDamped σ f := by
    funext t
    by_cases ht : 0 < t
    · simp [laplaceDamped,ht,g,max_eq_right ht.le]
    · simp [laplaceDamped,ht]
  have hd := boundedVariationOn_laplaceDamped σ hvg
  rw [he] at hd
  have h := truncatedBromwich_tendsto_damped_midpoint (neg_lt_zero.mpr hb) hb hd hf
  have hmem : Icc (0:ℝ) b ∈ 𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
      with t ht ht' using ⟨le_of_lt ht,ht'.le⟩
  obtain ⟨R,hR⟩ := hv.exists_tendsto_right 0
  rw [nhdsWithin_inter_of_mem hmem] at hR
  have hL : Tendsto (laplaceDamped σ f) (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < (0:ℝ))
    simp [laplaceDamped,ht.not_gt]
  have h₁ := tendsto_laplaceDamped_of_pos (σ := σ) hR (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin
  rw [rightLim_eq_of_tendsto hR]
  simpa only [leftLim_eq_of_tendsto hL,rightLim_eq_of_tendsto h₁,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,one_mul,zero_add] using h

/-- If the transform is integrable along the line, the full Bromwich
integral gives the midpoint at a positive argument. -/
theorem bromwichIntegral_eq_midpoint {f : ℝ → ℂ} {a x b σ : ℝ} (hx : 0 < x)
    (hax : a < x) (hxb : x < b) (hv : BoundedVariationOn f (Icc a b))
    (hf : Integrable (laplaceDamped σ f))
    (hF : Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I))) :
    bromwichIntegral (laplaceTransform f) σ x = (leftLim f x + rightLim f x)/2 :=
  tendsto_nhds_unique (tendsto_truncatedBromwich hF x)
    (complex_laplace_jordan_inversion hx hax hxb hv hf)

/-- At zero, the absolutely convergent Bromwich integral gives half
the right limit. -/
theorem bromwichIntegral_eq_half_rightLim {f : ℝ → ℂ} {b σ : ℝ} (hb : 0 < b)
    (hv : BoundedVariationOn f (Icc 0 b)) (hf : Integrable (laplaceDamped σ f))
    (hF : Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I))) :
    bromwichIntegral (laplaceTransform f) σ 0 = rightLim f 0 / 2 :=
  tendsto_nhds_unique (tendsto_truncatedBromwich hF 0)
    (complex_laplace_jordan_inversion_zero hb hv hf)

end AnalyticNumberTheory.AnalyticTools

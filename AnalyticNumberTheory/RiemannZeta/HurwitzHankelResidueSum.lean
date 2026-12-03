import AnalyticNumberTheory.AnalyticTools.HankelDeformation
import AnalyticNumberTheory.RiemannZeta.HurwitzLogPoles
import AnalyticNumberTheory.RiemannZeta.HurwitzOuterLimit

/-! # The sum of the residues crossed by an expanding Hurwitz contour -/

noncomputable section
open Set Complex Real MeasureTheory Finset Filter
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open scoped Topology Classical
namespace AnalyticNumberTheory.RiemannZeta

/-- The inner Hankel circle can be chosen strictly inside the first odd-pi circle. -/
theorem exists_small_hurwitzHankelRadius (a : ℝ) :
    ∃ x, HurwitzHankelRadius a x ∧ x<Real.log π := by
  obtain ⟨x,hx⟩ := exists_hurwitzHankelRadius a
  refine ⟨min x (Real.log π-1),fun z hz h => hx z hz (h.trans (Real.exp_le_exp.mpr (min_le_left ..))),?_⟩
  exact (min_le_right ..).trans_lt (by linarith)

/-- Residue of the lifted integrand, evaluated at the poles in the log rectangle. -/
def hurwitzLogResidue (a : ℝ) (s p : ℂ) : ℂ := Complex.exp ((s-1)*p-(a:ℂ)*Complex.exp p)

/-- Expanding to the Nth odd-pi circle crosses precisely the two rows of N simple poles. -/
theorem hurwitzHankel_outer_sub {a x : ℝ} (ha : 0<a) (hx : x<Real.log π) (s : ℂ) (N : ℕ) :
    hurwitzHankel a (Real.log (hurwitzOuterRadius N)) s-hurwitzHankel a x s =
      2*π*I*∑ p ∈ hurwitzLogPoleSet N, hurwitzLogResidue a s p := by
  let X := Real.log (hurwitzOuterRadius N)
  have hxX : x<X := hx.trans_le (Real.log_le_log Real.pi_pos (by
    unfold hurwitzOuterRadius;nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) N)]))
  have hc : ContinuousOn (fun t : ℝ => hurwitzMellinKernel a t) (Ici (Real.exp x)) := by
    intro t ht
    exact ((differentiableAt_hurwitzMellinKernel a (show 0<(t:ℂ).re from (Real.exp_pos x).trans_le ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  apply hankelMellin_deform_simplePoles hxX (hc.mono Icc_subset_Ici_self)
    (integrable_mellinTail ha (Real.exp_pos x) hc (hurwitzMellinKernel_isBigO_atTop a) s)
    (hurwitzLogPoleSet N) (hurwitzLogResidue a s) (fun _ hp => hurwitzLogPoleSet_interior hx.le hp)
  · intro w hw hn
    have hd : 1-Complex.exp (-Complex.exp w) ≠ 0 := fun h => hn ((hurwitzLogPoleSet_exact hw.2 hw.1.2).mp h)
    unfold hankelLogKernel hurwitzMellinKernel
    fun_prop (disch := exact hd)
  · intro p hp
    have H := hurwitzLogPoleSet_interior hx.le hp
    have hd := (hurwitzLogPoleSet_exact (Ioo_subset_Icc_self H.2) H.1.2.le).mpr hp
    exact hurwitzLogKernel_principal_part a s p (sub_eq_zero.mp hd).symm

/-- In the left half-plane the finite residue sums, multiplied by 2πi, converge
to the negative of the original inner Hankel contour. -/
theorem tendsto_hurwitzLogResidue_sum {a x : ℝ} (ha : a∈Ioc (0:ℝ) 1) (hx : x<Real.log π)
    {s : ℂ} (hs : s.re<0) :
    Tendsto (fun N => 2*π*I*∑ p ∈ hurwitzLogPoleSet N, hurwitzLogResidue a s p)
      atTop (𝓝 (-hurwitzHankel a x s)) := by
  have H := (tendsto_hurwitzHankel_outer ⟨ha.1.le,ha.2⟩ hs).sub_const (hurwitzHankel a x s)
  rw [zero_sub] at H
  exact H.congr fun N => hurwitzHankel_outer_sub ha.1 hx s N

/-- The residue sum is the sum along the upper row plus the sum along the lower row. -/
theorem sum_hurwitzLogPoleSet (N : ℕ) (f : ℂ→ℂ) :
    ∑ p ∈ hurwitzLogPoleSet N, f p =
      (∑ n ∈ range N, f (hurwitzLogPole n (π/2)))+(∑ n ∈ range N, f (hurwitzLogPole n (3*π/2))) := by
  have hinj (φ : ℝ) : Function.Injective (fun n => hurwitzLogPole n φ) := by
    intro i j he
    have h := congrArg Complex.re he
    have H := Real.log_injOn_pos (hurwitzPoleHeight_pos i) (hurwitzPoleHeight_pos j) h
    change 2*π*((i:ℝ)+1)=2*π*((j:ℝ)+1) at H
    have h' := mul_left_cancel₀ (show (2:ℝ)*π≠0 by positivity) H
    exact_mod_cast (add_right_cancel h' : (i:ℝ)=(j:ℝ))
  have hd : Disjoint ((range N).image (fun n => hurwitzLogPole n (π/2)))
      ((range N).image (fun n => hurwitzLogPole n (3*π/2))) := by
    apply Finset.disjoint_left.mpr
    rintro _ h₁ h₂
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,he⟩ := mem_image.mp h₂
    have h := congrArg Complex.im he
    change 3*π/2=π/2 at h
    linarith [Real.pi_pos]
  rw [hurwitzLogPoleSet,sum_union hd,sum_image (fun _ _ _ _ h => hinj _ h),sum_image (fun _ _ _ _ h => hinj _ h)]

end AnalyticNumberTheory.RiemannZeta

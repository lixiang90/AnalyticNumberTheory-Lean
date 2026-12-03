import Mathlib.Analysis.Calculus.Deriv.Shift
import AnalyticNumberTheory.AnalyticTools.GammaLaplaceDerivatives
import AnalyticNumberTheory.AnalyticTools.OscillatoryGamma
import AnalyticNumberTheory.AnalyticTools.LipschitzSummation
import AnalyticNumberTheory.AnalyticTools.Summation.HalfLineEulerMaclaurin

/-! # Euler–Maclaurin summation of the exponentially damped Hurwitz series -/

noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The endpoint terms and Bernoulli integral left after removing the full gamma
integral from a shifted, exponentially damped sum. -/
def hurwitzAbelCorrection (a : ℝ) (s : ℂ) (ε : ℝ) : ℂ :=
  -(∫ t in Ioc 0 a,gammaLaplaceKernel s ε t)+gammaLaplaceKernel s ε a/2-
    (bernoulliKernel 2 0:ℂ)*gammaLaplaceDerivative s ε a-
    ∫ t in Ioi (0:ℝ),(bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s ε (t+a)

private theorem shift_preimage (a : ℝ) : (fun t : ℝ => t+a) ⁻¹' Ioi a=Ioi 0 := by
  ext t
  change a<t+a ↔ 0<t
  constructor <;> intro h <;> linarith

private theorem integrable_shift {E : Type*} [NormedAddCommGroup E] {g : ℝ→E} {a : ℝ}
    (h : IntegrableOn g (Ioi a)) : IntegrableOn (fun t => g (t+a)) (Ioi 0) := by
  have H := ((measurePreserving_add_right volume a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a)).mpr h
  rwa [shift_preimage] at H

private theorem cont_second (s z : ℂ) {a : ℝ} (ha : 0<a) :
    ContinuousOn (fun t : ℝ => gammaLaplaceSecondDerivative s z (t+a)) (Ici 0) := by
  intro t ht
  have h (w : ℂ) : ContinuousAt (fun u : ℝ => gammaLaplaceKernel w z (u+a)) t :=
    (hasDerivAt_gammaLaplaceKernel w z (add_pos_of_nonneg_of_pos ht ha)).continuousAt.comp (f:=fun u : ℝ => u+a)
      (continuous_id.add_const a).continuousAt
  unfold gammaLaplaceSecondDerivative
  exact (((continuousAt_const.mul (h _)).sub (continuousAt_const.mul (h _))).add
    (continuousAt_const.mul (h _))).continuousWithinAt

private theorem remainder_bound {a : ℝ} (ha : 0<a) {s : ℂ} (hs : s.re<2) :
    ∃ B : ℝ→ℝ,IntegrableOn B (Ioi 0) ∧ ∀ (ε : ℝ),0≤ε → ∀ t∈Ioi (0:ℝ),
      ‖(bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s ε (t+a)‖≤B t := by
  obtain ⟨M,_,hM⟩ := bernoulliKernel_bounded 2
  let C := ‖s-1‖*‖s-2‖+2*‖s-1‖+2
  have hi := integrable_shift (integrableOn_Ioi_rpow_of_lt (by linarith : s.re-3< -1) ha)
  refine ⟨fun t => (M*C)*(t+a)^(s.re-3),hi.const_mul _,?_⟩
  intro ε hε t ht
  have h := norm_gammaLaplaceSecondDerivative_le s hε (add_pos ht ha)
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (hM t) h (norm_nonneg _) ((abs_nonneg _).trans (hM t))

private theorem meas_remainder (a : ℝ) (ha : 0<a) (s : ℂ) (ε : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => (bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s ε (t+a))
      (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  exact (Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by decide : 2≠1))).continuousOn.mul
    ((cont_second s ε ha).mono Ioi_subset_Ici_self)

/-- Exact difference between the damped positive lattice sum and its gamma integral
on the strip where the second-order remainder admits an integrable majorant. -/
theorem dampedHurwitz_sub_gamma {a ε : ℝ} (ha : 0<a) (hε : 0<ε) {s : ℂ}
    (hl : 0<s.re) (hr : s.re<2) :
    (∑' n : ℕ,gammaLaplaceKernel s ε ((n:ℝ)+a))-(ε:ℂ)^(-s)*Complex.Gamma s=
      hurwitzAbelCorrection a s ε := by
  have hpos : 0<(ε:ℂ).re := hε
  have hsum (w : ℂ) : Summable (fun n : ℕ => gammaLaplaceKernel w ε ((n:ℝ)+a)) := by
    simpa only [gammaLaplaceKernel,Complex.ofReal_add,Complex.ofReal_natCast,mul_comm] using
      summable_shifted_gamma_density w hpos ha
  have hder : Tendsto (fun n : ℕ => gammaLaplaceDerivative s ε ((n:ℝ)+a)) atTop (𝓝 0) := by
    simpa only [gammaLaplaceDerivative,mul_zero,sub_zero] using
      (((hsum (s-1)).tendsto_atTop_zero.const_mul (s-1)).sub ((hsum s).tendsto_atTop_zero.const_mul (ε:ℂ)))
  have htotal := integrable_gammaLaplaceKernel hl hpos
  have htail := htotal.mono_set (Ioi_subset_Ioi ha.le)
  obtain ⟨B,hB,hbound⟩ := remainder_bound ha hr
  have hR := hB.mono' (meas_remainder a ha s ε) ((ae_restrict_mem measurableSet_Ioi).mono (hbound ε hε.le))
  have h := tsum_eulerMaclaurin_halfLine_two
    (f:=fun t : ℝ => gammaLaplaceKernel s ε (t+a))
    (f':=fun t : ℝ => gammaLaplaceDerivative s ε (t+a))
    (f'':=fun t : ℝ => gammaLaplaceSecondDerivative s ε (t+a))
    (fun t ht => (hasDerivAt_gammaLaplaceKernel s ε (add_pos_of_nonneg_of_pos ht ha)).comp_add_const t a)
    (fun t ht => (hasDerivAt_gammaLaplaceDerivative s ε (add_pos_of_nonneg_of_pos ht ha)).comp_add_const t a)
    (cont_second s ε ha) (hsum s) hder (integrable_shift htail) hR
  have hshift := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) (gammaLaplaceKernel s ε) (Ioi a)
  rw [shift_preimage] at hshift
  have hmain := integral_gammaLaplaceKernel_rightHalfPlane hl hpos
  change (∫ t in Ioi (0:ℝ),gammaLaplaceKernel s ε t)=_ at hmain
  rw [←Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (htotal.mono_set Ioc_subset_Ioi_self) htail] at hmain
  simp only [zero_add] at h
  dsimp only [hurwitzAbelCorrection]
  rw [h,hshift,←hmain]
  ring

/-- Right continuity at zero damping, with a common integrable bound for the
second-order Bernoulli remainder. -/
theorem tendsto_hurwitzAbelCorrection {a : ℝ} (ha : 0<a) {s : ℂ} (hl : 0<s.re) (hr : s.re<2) :
    Tendsto (hurwitzAbelCorrection a s) (𝓝[>] 0) (𝓝 (hurwitzAbelCorrection a s 0)) := by
  obtain ⟨B,hB,hbound⟩ := remainder_bound ha hr
  have hR : Tendsto (fun ε : ℝ => ∫ t in Ioi (0:ℝ),
      (bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s ε (t+a)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0:ℝ),(bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s (0:ℝ) (t+a))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall (meas_remainder a ha s)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0<ε)
      exact (ae_restrict_mem measurableSet_Ioi).mono (hbound ε hε.le)
    · exact hB
    · apply ae_of_all
      intro t
      have hc : Continuous (fun ε : ℝ =>
          (bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s ε (t+a)) := by
        unfold gammaLaplaceSecondDerivative gammaLaplaceKernel;fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hhead := tendsto_gammaLaplaceKernel_integral_boundary s 0 (by simp)
    (measurableSet_Ioc (a:=0) (b:=a)) (fun t ht => ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<s.re-1)))
  simp only [add_zero] at hhead
  have hK (w : ℂ) : Continuous (fun ε : ℝ => gammaLaplaceKernel w ε a) :=
    ((Complex.continuous_ofReal.neg.mul_const (a:ℂ)).cexp).mul_const _
  have hD : Continuous (fun ε : ℝ => gammaLaplaceDerivative s ε a) :=
    (continuous_const.mul (hK (s-1))).sub (Complex.continuous_ofReal.mul (hK s))
  have hk := ((hK s).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hd := (hD.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact ((hhead.neg.add (hk.div_const 2)).sub (hd.const_mul (bernoulliKernel 2 0:ℂ))).sub hR

end AnalyticNumberTheory.RiemannZeta

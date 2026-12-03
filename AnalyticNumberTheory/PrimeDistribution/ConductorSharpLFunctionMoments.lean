import AnalyticNumberTheory.PrimeDistribution.ConductorBlockMeans
import AnalyticNumberTheory.DirichletLFunctions.PerronWeightedMoments
import AnalyticNumberTheory.DirichletSeries.SharpPerronMeanBounds

/-! # Whole-line fourth moments of L and its derivative on a conductor interval -/

noncomputable section
open Finset Complex Real MeasureTheory
open scoped Classical
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DirichletLFunctions

/-- On every positive level the function on the dependent character family
agrees with the ordinary Dirichlet L-function as a function of s. -/
theorem familyLFunction_eq_of_neZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    familyLFunction ⟨q,χ⟩ = χ.LFunction := by
  funext s; simp only [familyLFunction,dif_neg (NeZero.ne q)]

/-- Values and first derivatives vary continuously with the height on the
critical line for the entire dependent family, including the zero-level convention. -/
theorem continuous_familyLFunction_critical (p : (q : ℕ) × DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => familyLFunction p ((1/2 : ℂ)+t*I)) ∧
    Continuous (fun t : ℝ => deriv (familyLFunction p) ((1/2 : ℂ)+t*I)) := by
  obtain ⟨q,χ⟩ := p
  by_cases hq : q=0
  · have he : familyLFunction ⟨q,χ⟩ = fun _ => 0 := by funext s; simp [familyLFunction,hq]
    simp only [he,deriv_const,Pi.zero_apply]; exact ⟨continuous_const,continuous_const⟩
  · haveI : NeZero q := ⟨hq⟩
    rw [familyLFunction_eq_of_neZero]
    have h (t : ℝ) := analyticAt_LFunction_re_lt_one χ (z:=(1/2 : ℂ)+t*I) (by norm_num)
    exact ⟨continuous_iff_continuousAt.mpr fun t => (h t).continuousAt.comp
      (f:=fun u : ℝ => (1/2 : ℂ)+u*I) (by fun_prop),
      continuous_iff_continuousAt.mpr fun t => (h t).deriv.continuousAt.comp
      (f:=fun u : ℝ => (1/2 : ℂ)+u*I) (by fun_prop)⟩

end AnalyticNumberTheory.DirichletLFunctions

open AnalyticNumberTheory.DirichletLFunctions
namespace AnalyticNumberTheory.PrimeDistribution

private theorem sharp_fourth_of_truncated (G : ((q : ℕ) × DirichletCharacter ℂ q) → ℂ → ℂ)
    (cg : ∀ p, Continuous (fun t : ℝ => G p ((1/2 : ℂ)+t*I))) (k : ℕ)
    (trunc : ∃ C > 0, ∀ {R : ℕ} {T : ℝ}, 1 ≤ R → 2 ≤ T →
      (∑ p ∈ primitiveCharacterFamily R, (p.1.totient : ℝ)⁻¹ *
        ∫ t in -T..T, ‖G p ((1/2 : ℂ)+t*I)‖^4/‖(1/2 : ℂ)+t*I‖) ≤ C*R*(Real.log (R*T))^k) :
    ∃ C > 0, ∀ (Q : ℕ) {R : ℕ} {H : ℝ}, 1 ≤ R → 2 ≤ H →
      let M := fun t : ℝ => conductorBlockMean Q R (fun p => ‖G p ((1/2 : ℂ)+t*I)‖^4)
      Integrable (fun t : ℝ => sharpPerronWeight (1/2) H t*M t) ∧
      (∫ t : ℝ, sharpPerronWeight (1/2) H t*M t) ≤ C*R*(Real.log (R*H))^k := by
  obtain ⟨K,hK,finite⟩ := trunc
  obtain ⟨D,hD,whole⟩ := sharpPerron_integral_of_truncated_moment k
  refine ⟨D*K,by positivity,?_⟩
  intro Q R H hR hH M
  let d (t : ℝ) := ‖(1/2 : ℂ)+t*I‖
  have cd : Continuous d := by dsimp only [d];fun_prop
  have hd (t : ℝ) : d t ≠ 0 := norm_ne_zero_iff.mpr fun he => by have := congrArg Complex.re he; norm_num at this
  have cM : Continuous M := continuous_finsetSum _ fun p _ => ((cg p).norm.pow 4).const_mul _
  have positive (t : ℝ) : 0 ≤ M t := sum_nonneg fun _ _ => by positivity
  have hsub : conductorBlockCharacters Q R ⊆ primitiveCharacterFamily R := by
    intro p hp
    obtain ⟨hq,hχ⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨(Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2⟩,hχ⟩
  have hm (T : ℝ) (hT : H ≤ T) : (∫ t in -T..T,M t/d t) ≤ K*R*(Real.log (R*T))^k := by
    have he (t : ℝ) : M t/d t = ∑ p ∈ conductorBlockCharacters Q R, (p.1.totient : ℝ)⁻¹ *
        (‖G p ((1/2 : ℂ)+t*I)‖^4/d t) := by
      simp only [M,conductorBlockMean,sum_div,mul_div_assoc]
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (f:=fun (p : (q : ℕ) × DirichletCharacter ℂ q) (t : ℝ) =>
      (p.1.totient : ℝ)⁻¹*(‖G p ((1/2 : ℂ)+t*I)‖^4/d t)) (fun p _ =>
      ((((cg p).norm.pow 4).div cd hd).const_mul ((p.1.totient : ℝ)⁻¹)).intervalIntegrable ..)]
    simp_rw [intervalIntegral.integral_const_mul]
    apply le_trans _ (finite hR (hH.trans hT))
    exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun t _ => by dsimp only [d]; positivity))
  obtain ⟨hi,hb⟩ := whole (by norm_num : (0 : ℝ) < 1/2) hH (Nat.one_le_cast.mpr hR)
    (mul_nonneg hK.le (Nat.cast_nonneg R)) cM positive (fun T hT => by
      simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using hm T hT)
  exact ⟨hi,hb.trans_eq (by ring)⟩

/-- Fourth powers of primitive L-values on the full critical line under the
sharp Perron weight cost one conductor factor and five logarithms. -/
theorem conductor_sharp_L_fourth_moment :
    ∃ C > 0, ∀ (Q : ℕ) {R : ℕ} {H : ℝ}, 1 ≤ R → 2 ≤ H →
      let M := fun t : ℝ => conductorBlockMean Q R (fun p => ‖familyLFunction p ((1/2 : ℂ)+t*I)‖^4)
      Integrable (fun t : ℝ => sharpPerronWeight (1/2) H t*M t) ∧
      (∫ t : ℝ, sharpPerronWeight (1/2) H t*M t) ≤ C*R*(Real.log (R*H))^5 :=
  sharp_fourth_of_truncated _ (fun p => (continuous_familyLFunction_critical p).1) 5 primitive_perron_fourth_moment

/-- First derivatives of the same primitive family satisfy a fourth moment
with nine logarithms under the whole-line sharp weight. -/
theorem conductor_sharp_deriv_L_fourth_moment :
    ∃ C > 0, ∀ (Q : ℕ) {R : ℕ} {H : ℝ}, 1 ≤ R → 2 ≤ H →
      let M := fun t : ℝ => conductorBlockMean Q R (fun p => ‖deriv (familyLFunction p) ((1/2 : ℂ)+t*I)‖^4)
      Integrable (fun t : ℝ => sharpPerronWeight (1/2) H t*M t) ∧
      (∫ t : ℝ, sharpPerronWeight (1/2) H t*M t) ≤ C*R*(Real.log (R*H))^9 :=
  sharp_fourth_of_truncated _ (fun p => (continuous_familyLFunction_critical p).2) 9 primitive_perron_deriv_fourth_moment

end AnalyticNumberTheory.PrimeDistribution

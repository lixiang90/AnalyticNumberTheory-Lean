import AnalyticNumberTheory.AnalyticTools.LogPowerTailIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! # A logarithmic weight with a variable frequency cutoff -/

noncomputable section

open Real Set MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools

/-- After the change of ordinate u = |t|+2, the two bounds for a
differenced Perron kernel have sizes 1/u and X/u². -/
def logarithmicCutoffWeight (X t : ℝ) : ℝ :=
  Real.log (|t| + 2) * min (1 / (|t| + 2)) (X / (|t| + 2) ^ 2)

/-- The even logarithmic majorant is integrable and its integral is exact.
The finite part contributes a square of a logarithm, and the tail a linear term. -/
theorem integral_logarithmicCutoffWeight {X : ℝ} (hX : 2 ≤ X) :
    Integrable (logarithmicCutoffWeight X) ∧
      (∫ t : ℝ, logarithmicCutoffWeight X t) =
        (Real.log X) ^ 2 - (Real.log 2) ^ 2 + 2 * (Real.log X + 1) := by
  let F (u : ℝ) := Real.log u * min (1 / u) (X / u ^ 2)
  have hX₀ : 0 < X := by linarith
  have hleft {u : ℝ} (hu : u ∈ Icc 2 X) : F u = Real.log u / u := by
    have hu₀ : 0 < u := by linarith [hu.1]
    have h : 1 / u ≤ X / u ^ 2 := by
      rw [div_le_div_iff₀ hu₀ (sq_pos_of_pos hu₀)]
      nlinarith [mul_le_mul_of_nonneg_right hu.2 hu₀.le]
    dsimp only [F]; rw [min_eq_left h]; ring
  have hright {u : ℝ} (hu : u ∈ Ioi X) : F u = X * (Real.log u * u ^ (-(1 : ℝ) - 1)) := by
    have hu₀ : 0 < u := hX₀.trans hu
    have h : X / u ^ 2 ≤ 1 / u := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hu₀) hu₀]
      nlinarith [mul_le_mul_of_nonneg_right hu.le hu₀.le]
    rw [show (-(1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu₀.le, Real.rpow_natCast]
    dsimp only [F]; rw [min_eq_right h]; ring
  have hd (u : ℝ) (hu : u ∈ uIcc 2 X) :
      HasDerivAt (fun v : ℝ => (Real.log v)^2/2) (Real.log u / u) u := by
    rw [uIcc_of_le hX] at hu
    have hu₀ : 0 < u := by linarith [hu.1]
    convert ((Real.hasDerivAt_log hu₀.ne').pow 2).div_const 2 using 1 <;> norm_num <;> ring
  have hcont : ContinuousOn (fun u : ℝ => Real.log u / u) (uIcc 2 X) := by
    rw [uIcc_of_le hX]
    exact (Real.continuousOn_log.mono (fun u hu => (show u ≠ 0 by linarith [hu.1]))).div continuous_id.continuousOn
      (fun u hu => by dsimp; linarith [hu.1])
  have hI := hcont.intervalIntegrable (μ := volume)
  have hL := (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp hI
  have hFL : IntegrableOn F (Ioc 2 X) := hL.congr_fun (fun u hu => (hleft ⟨hu.1.le,hu.2⟩).symm) measurableSet_Ioc
  have hFL' : (∫ u in Ioc 2 X, F u) = (Real.log X)^2/2 - (Real.log 2)^2/2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => hleft ⟨hu.1.le,hu.2⟩),
      ← intervalIntegral.integral_of_le hX]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI
  obtain ⟨hR, hR'⟩ := integral_log_mul_rpow_tail (T := X) (p := 1) (by linarith) one_pos
  have hFR : IntegrableOn F (Ioi X) := IntegrableOn.congr_fun (hR.const_mul X) (fun u hu => (hright hu).symm) measurableSet_Ioi
  have hFR' : (∫ u in Ioi X, F u) = Real.log X + 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => hright hu), integral_const_mul, hR']
    simp [Real.rpow_neg hX₀.le, hX₀.ne']
    <;> field_simp
  have htwo : (∫ u in Ioi 2, F u) = (Real.log X)^2/2 - (Real.log 2)^2/2 + (Real.log X + 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hX, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFL hFR, hFL', hFR']
  have hshift : (∫ t in Ioi (0 : ℝ), F (t + 2)) = ∫ u in Ioi 2, F u := by
    have he : MeasurableEmbedding fun u : ℝ => u + 2 := (Homeomorph.addRight (2 : ℝ)).measurableEmbedding
    have h := he.setIntegral_map (μ := volume) F (Ioi 2)
    rw [map_add_right_eq_self] at h
    simpa [preimage_add_const_Ioi, Function.comp_def] using h.symm
  have he : (∫ t : ℝ, logarithmicCutoffWeight X t) =
      (Real.log X)^2 - (Real.log 2)^2 + 2 * (Real.log X + 1) := by
    change (∫ t : ℝ, (fun u : ℝ => F (u + 2)) |t|) = _
    rw [integral_comp_abs (f := fun u : ℝ => F (u + 2)), hshift, htwo]; ring
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  nlinarith [sq_nonneg (Real.log X - Real.log 2), mul_nonneg (sub_nonneg.mpr hmono) h₂.le]

end AnalyticNumberTheory.AnalyticTools

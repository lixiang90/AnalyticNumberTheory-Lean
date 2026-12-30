import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ZeroPoleCounts

/-! # Radial integrals for the two counting functions in Jensen's formula -/

noncomputable section
open MeasureTheory Set Metric MeromorphicOn
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- Integrating the multiplicity of zeros against dt/t yields the logarithmic
sum of zeros, with the order at the center removed before integration. -/
theorem zeroCount_integral (hR : 0 ≤ R) (hf : MeromorphicOn f (closedBall c R)) :
    IntegrableOn (fun t => ((zeroCount f c t : ℝ) - zeroCount f c 0)/t) (Ioc 0 R) ∧
    (∫ t in Ioc (0:ℝ) R, ((zeroCount f c t : ℝ) - zeroCount f c 0)/t) =
      ∑ᶠ z, ((divisor f (closedBall c R) z).toNat : ℝ) * Real.log (R/‖c-z‖) := by
  simp only [zeroCount_eq_weighted]
  exact weightedDivisorCount_integral (w := fun n => (n.toNat:ℝ)) (by simp) hf hR

/-- The pole count gives the corresponding nonnegative logarithmic sum over poles. -/
theorem poleCount_integral (hR : 0 ≤ R) (hf : MeromorphicOn f (closedBall c R)) :
    IntegrableOn (fun t => ((poleCount f c t : ℝ) - poleCount f c 0)/t) (Ioc 0 R) ∧
    (∫ t in Ioc (0:ℝ) R, ((poleCount f c t : ℝ) - poleCount f c 0)/t) =
      ∑ᶠ z, ((-divisor f (closedBall c R) z).toNat : ℝ) * Real.log (R/‖c-z‖) := by
  simp only [poleCount_eq_weighted]
  exact weightedDivisorCount_integral (w := fun n => ((-n).toNat:ℝ)) (by simp) hf hR

/-- The signed count in a disk of radius zero is the order at its center. -/
theorem zeroCount_sub_poleCount_zero (hf : MeromorphicAt f c) :
    (zeroCount f c 0 : ℝ) - poleCount f c 0 = ((meromorphicOrderAt f c).untop₀ : ℝ) := by
  rw [zeroCount_sub_poleCount, weightedDivisorCount_zero (by simp) hf]

/-- At a regular nonzero center neither kind of point contributes at radius zero. -/
theorem zeroCount_poleCount_zero (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    zeroCount f c 0 = 0 ∧ poleCount f c 0 = 0 := by
  have h₁ := zeroCount_eq_weighted f c 0
  have h₂ := poleCount_eq_weighted f c 0
  rw [weightedDivisorCount_zero (by simp) ha.meromorphicAt, ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr hc] at h₁ h₂
  exact ⟨by simpa using h₁, by simpa using h₂⟩

/-- Full radial form of Jensen's identity. The center can itself be a zero or a pole,
in which case its signed order is subtracted from the running count. -/
theorem jensen_formula_radial_meromorphic (hR : 0 < R) (hf : MeromorphicOn f (closedBall c R)) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      (∫ t in Ioc (0:ℝ) R,
        ((zeroCount f c t : ℝ) - poleCount f c t - (meromorphicOrderAt f c).untop₀)/t) +
        (meromorphicOrderAt f c).untop₀ * Real.log R +
        Real.log ‖meromorphicTrailingCoeffAt f c‖ := by
  have he := (weightedDivisorCount_integral (w := fun n => (n:ℝ)) (by simp) hf hR.le).2
  have hc := mem_closedBall_self (x := c) hR.le
  rw [weightedDivisorCount_zero (by simp) (hf c hc)] at he
  simp_rw [zeroCount_sub_poleCount]
  rw [he, jensen_formula_meromorphic hR hf, hf.divisor_apply hc]

/-- The radial formula at a regular nonzero center on a disk that can contain poles. -/
theorem jensen_formula_radial (hR : 0 < R) (hf : MeromorphicOn f (closedBall c R))
    (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      (∫ t in Ioc (0:ℝ) R, ((zeroCount f c t : ℝ) - poleCount f c t)/t) + Real.log ‖f c‖ := by
  rw [jensen_formula_radial_meromorphic hR hf, ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr hc, ha.meromorphicTrailingCoeffAt_of_ne_zero hc]
  simp

/-- For a holomorphic function the radial Jensen integral involves only the zeros. -/
theorem jensen_formula_radial_analytic (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      (∫ t in Ioc (0:ℝ) R, (zeroCount f c t : ℝ)/t) + Real.log ‖f c‖ := by
  rw [jensen_formula_radial hR hf.meromorphicOn (hf c (mem_closedBall_self hR.le)) hc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  simp [poleCount_eq_zero_of_analytic (hf.mono (closedBall_subset_closedBall ht.2))]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

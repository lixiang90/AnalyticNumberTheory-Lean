import AnalyticNumberTheory.DirichletSeries.FrequencyRayBounds

/-! # Integrating general Dirichlet series along a horizontal ray -/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {s : ℂ}

/-- Coefficients of the integral to the right. The coefficient at a zero
frequency is set to zero, using the convention for division by zero. -/
def divFrequency (F : DirichletFrequency) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n / (F n : ℂ)

/-- Vanishing of the constant term provides a positive gap on the support. -/
theorem exists_frequency_gap (ha : F 0 = 0 → a 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, F n < δ → a n = 0 := by
  rcases F.nonneg_zero.eq_or_lt with h|h
  · refine ⟨F 1,h.trans_lt (F.strictMono Nat.zero_lt_one),fun n hn => ?_⟩
    have hn₀ : n = 0 := Nat.lt_one_iff.mp (F.strictMono.lt_iff_lt.mp hn)
    exact hn₀.symm ▸ ha h.symm
  · exact ⟨F 0,h,fun n hn => ((F.strictMono.monotone (Nat.zero_le n)).not_gt hn).elim⟩

private theorem zero_coeff (ha : F 0 = 0 → a 0 = 0) {n : ℕ} (hn : F n = 0) :
    a n = 0 := by
  have he : F 0 = 0 := le_antisymm ((F.strictMono.monotone (Nat.zero_le n)).trans_eq hn)
    F.nonneg_zero
  rw [F.strictMono.injective (hn.trans he.symm)]
  exact ha he

private theorem integrableOn_ray_term (ha : F 0 = 0 → a 0 = 0) (s : ℂ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => a n * Complex.exp (-(s+t) * F n)) (Ioi 0) := by
  rcases (F.nonneg n).eq_or_lt with h|h
  · simp [zero_coeff ha h.symm]
  simp_rw [F.term_add_real]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0).smul_const _

/-- Horizontal integration of a finite section divides its coefficients by
the frequencies, provided the constant term vanishes. -/
theorem integral_partialSum_ray (ha : F 0 = 0 → a 0 = 0) (s : ℂ) (N : ℕ) :
    (∫ t : ℝ in Ioi 0, F.partialSum a (s+t) N) = F.partialSum (F.divFrequency a) s N := by
  unfold partialSum
  rw [integral_finsetSum _ (fun n _ => integrableOn_ray_term ha s n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases (F.nonneg n).eq_or_lt with h|h
  · simp [divFrequency,zero_coeff ha h.symm]
  simp_rw [F.term_add_real]
  rw [integral_smul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr h),mul_zero,Real.exp_zero,
    neg_div_neg_eq,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,divFrequency]
  ring

/-- The ordered partial sums may be integrated up to infinity along the
horizontal ray. There is no assumption of absolute convergence at the endpoint. -/
theorem ConvergesAt.integrable_tendsto_integral_ray (hs : F.ConvergesAt a s)
    (ha : F 0 = 0 → a 0 = 0) :
    IntegrableOn (fun t : ℝ => F.sum a (s+t)) (Ioi 0) ∧
      Tendsto (F.partialSum (F.divFrequency a) s) atTop
        (𝓝 (∫ t : ℝ in Ioi 0, F.sum a (s+t))) := by
  obtain ⟨δ,hδ,hgap⟩ := exists_frequency_gap ha
  obtain ⟨C,_,hC⟩ := hs.exists_ray_bound hgap
  let P (N : ℕ) (t : ℝ) := F.partialSum a (s+t) N
  let B (t : ℝ) := Real.exp (-δ*t) * C
  have hi : IntegrableOn B (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).mul_const C
  have hm (N : ℕ) : AEStronglyMeasurable (P N) (volume.restrict (Ioi 0)) :=
    (show Continuous (P N) by unfold P partialSum; fun_prop).aestronglyMeasurable
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun N => P N t) atTop (𝓝 (F.sum a (s+t))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hs.of_re_lt (s := s+t) (by simpa using (show 0 < t from ht))).tendsto
  have hb (N : ℕ) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ‖P N t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hC N t ht.le
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,?_⟩
  · filter_upwards [ht,ae_restrict_mem (μ := volume) measurableSet_Ioi] with t hlim hpos
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun N => hC N t hpos.le)
  · simpa only [P,integral_partialSum_ray ha] using
      tendsto_integral_of_dominated_convergence B hm hi hb ht

/-- The series divided by its frequencies converges at each point
of ordered convergence of the original series with zero constant term. -/
theorem ConvergesAt.divFrequency (hs : F.ConvergesAt a s) (ha : F 0 = 0 → a 0 = 0) :
    F.ConvergesAt (F.divFrequency a) s :=
  ⟨_,(hs.integrable_tendsto_integral_ray ha).2⟩

/-- Horizontal integral formula at an arbitrary point of ordered convergence,
including points on the boundary. -/
theorem ConvergesAt.integral_ray (hs : F.ConvergesAt a s) (ha : F 0 = 0 → a 0 = 0) :
    (∫ t : ℝ in Ioi 0, F.sum a (s+t)) = F.sum (F.divFrequency a) s :=
  tendsto_nhds_unique (hs.integrable_tendsto_integral_ray ha).2 (hs.divFrequency ha).tendsto

/-- The same integral as a limit of finite horizontal segments. -/
theorem ConvergesAt.tendsto_integral_ray (hs : F.ConvergesAt a s) (ha : F 0 = 0 → a 0 = 0) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0:ℝ)..T, F.sum a (s+t))
      atTop (𝓝 (F.sum (F.divFrequency a) s)) := by
  rw [← hs.integral_ray ha]
  exact intervalIntegral_tendsto_integral_Ioi 0 (hs.integrable_tendsto_integral_ray ha).1 tendsto_id

/-- A bound for the integral in terms of the gap and the partial sums at the endpoint. -/
theorem ConvergesAt.norm_divFrequency_sum_le (hs : F.ConvergesAt a s)
    {δ C : ℝ} (hδ : 0 < δ) (hgap : ∀ n, F n < δ → a n = 0)
    (h : ∀ N, ‖F.partialSum a s N‖ ≤ C) :
    ‖F.sum (F.divFrequency a) s‖ ≤ C / δ := by
  rw [← hs.integral_ray (fun hz => hgap 0 (hz.trans_lt hδ))]
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, Real.exp (-δ*t) * C := by
      apply norm_integral_le_of_norm_le (g := fun t : ℝ => Real.exp (-δ*t) * C)
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).mul_const C)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact hs.norm_sum_add_real_le hgap h ht.le
    _ = _ := by
      rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hδ),mul_zero,Real.exp_zero,
        neg_div_neg_eq]
      ring

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

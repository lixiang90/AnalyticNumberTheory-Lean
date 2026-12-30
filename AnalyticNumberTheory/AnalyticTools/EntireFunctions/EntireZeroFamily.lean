import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData

/-! # The family of nonzero zeros of an entire function, counted with multiplicity -/

noncomputable section
open Filter Set Metric
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- Each nonzero point contributes one index for every natural number
strictly below the order of vanishing there. -/
abbrev NonzeroZeroIndex (f : ℂ → ℂ) :=
  {x : ℂ × ℕ // x.1 ≠ 0 ∧ x.2 < analyticOrderNatAt f x.1}

/-- The point underlying a copy of a nonzero zero. -/
def zeroLocation (f : ℂ → ℂ) (i : NonzeroZeroIndex f) : ℂ := i.val.1

variable {f : ℂ → ℂ}

/-- The origin is excluded from this family. -/
theorem zeroLocation_ne_zero (i : NonzeroZeroIndex f) : zeroLocation f i ≠ 0 := i.property.1

/-- Each member of the index family is a zero of the original entire function. -/
theorem apply_zeroLocation (hf : Differentiable ℂ f) (i : NonzeroZeroIndex f) :
    f (zeroLocation f i) = 0 := by
  by_contra h
  have he := (hf.differentiableOn.analyticOnNhd isOpen_univ _ (mem_univ _)).analyticOrderAt_eq_zero.mpr h
  have h₀ : analyticOrderNatAt f (zeroLocation f i) = 0 := by simp [analyticOrderNatAt, he]
  exact Nat.not_lt_zero _ (show i.val.2 < 0 by rw [← h₀]; exact i.property.2)

/-- The fiber over any nonzero point has cardinality equal to the order
of vanishing there. This also describes the empty fiber at a point which is not a zero. -/
theorem ncard_zeroLocation_fiber (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    {i | zeroLocation f i = z}.ncard = analyticOrderNatAt f z := by
  let e (k : Fin (analyticOrderNatAt f z)) : NonzeroZeroIndex f :=
    ⟨(z,k.val), hz, k.isLt⟩
  have hi : Function.Injective e := fun _ _ he =>
    Fin.ext (congrArg (fun i : NonzeroZeroIndex f => i.val.2) he)
  have he : {i | zeroLocation f i = z} = range e := by
    ext i
    constructor
    · rcases i with ⟨⟨w,n⟩,hw,hn⟩
      intro h
      change w = z at h
      subst w
      exact ⟨⟨n,hn⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      rfl
  rw [he, ncard_range_of_injective hi]
  simp

/-- A closed disk contains only finitely many copies of the nonzero zeros
of an entire function that is not identically zero. -/
theorem finite_zeroLocation_in_disk (hf : Differentiable ℂ f) (hne : f ≠ 0) (R : ℝ) :
    {i | ‖zeroLocation f i‖ ≤ R}.Finite := by
  classical
  obtain ⟨g,hg,hg₀,he,_⟩ := exists_div_pow_entire_of_differentiable hf hne 0
  have han : AnalyticOnNhd ℂ g (closedBall 0 (max R 0)) :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  let S := (zeroSet_finite (le_max_right R 0) han hg₀).toFinset
  let B := S.biUnion fun z => (Finset.range (analyticOrderNatAt f z)).image fun k => (z,k)
  refine (B.finite_toSet.preimage (f := fun i : NonzeroZeroIndex f => i.val)
    Subtype.val_injective.injOn).subset ?_
  intro i hi
  have hz : g (zeroLocation f i) = 0 := by
    have h := apply_zeroLocation hf i
    rw [he, sub_zero] at h
    exact (mul_eq_zero_iff_left (pow_ne_zero _ (zeroLocation_ne_zero i))).mp h
  rw [mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨zeroLocation f i, ?_, Finset.mem_image.mpr
    ⟨i.val.2, Finset.mem_range.mpr i.property.2, rfl⟩⟩
  rw [Set.Finite.mem_toFinset, mem_zeroSet, mem_closedBall, dist_zero_right]
  exact ⟨hi.trans (le_max_left R 0),hz⟩

/-- The norm of the zero family escapes every bounded set along the cofinite filter. -/
theorem tendsto_norm_zeroLocation (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    Tendsto (fun i => ‖zeroLocation f i‖) cofinite atTop := by
  refine tendsto_atTop.mpr fun R => mem_cofinite.mpr ?_
  refine (finite_zeroLocation_in_disk hf hne R).subset ?_
  intro i hi
  change ¬ R ≤ ‖zeroLocation f i‖ at hi
  exact (not_le.mp hi).le

/-- A suitable choice of primary degrees exists for the nonzero zeros of
any nonzero entire function, including those of infinite order. -/
theorem exists_weierstrassData_zeroLocation (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ p, WeierstrassData (zeroLocation f) p :=
  exists_weierstrassData zeroLocation_ne_zero (tendsto_norm_zeroLocation hf hne)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

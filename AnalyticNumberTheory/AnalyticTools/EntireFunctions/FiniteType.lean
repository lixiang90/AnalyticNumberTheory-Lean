import AnalyticNumberTheory.AnalyticTools.EntireFunctions.Order

/-! # Growth of finite type at a prescribed exponent -/

noncomputable section
open Complex Filter Metric
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- An entire function has finite type at exponent ρ if the bound with this exponent
itself holds outside the unit disk. No loss in the exponent is allowed. -/
def EntireFiniteType (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  Differentiable ℂ f ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (C * ‖z‖^ρ)

variable {f g : ℂ → ℂ} {ρ σ : ℝ}

/-- Increasing the exponent preserves finite type outside the unit disk. -/
theorem EntireFiniteType.mono (hf : EntireFiniteType f ρ) (h : ρ ≤ σ) : EntireFiniteType f σ := by
  obtain ⟨hd,C,hC,hf⟩ := hf
  exact ⟨hd,C,hC,fun z hz => (hf z hz).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz h) hC))⟩

/-- At a common exponent the constants of two factors add. -/
theorem EntireFiniteType.mul (hf : EntireFiniteType f ρ) (hg : EntireFiniteType g ρ) :
    EntireFiniteType (fun z => f z * g z) ρ := by
  obtain ⟨hd,C,hC,hf⟩ := hf
  obtain ⟨he,D,hD,hg⟩ := hg
  refine ⟨hd.mul he,C+D,add_nonneg hC hD,fun z hz => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _) (Real.exp_pos _).le

/-- A finite-type estimate implies an upper bound on the order. -/
theorem EntireFiniteType.entireOrderLe (hf : EntireFiniteType f ρ) : EntireOrderLe f ρ := by
  refine entireOrderLe_of_eventually_exp hf.1 (fun δ hδ => ?_)
  obtain ⟨C,_,hC⟩ := (hf.mono (le_add_of_nonneg_right hδ.le)).2
  exact ⟨1,C,1,le_rfl,fun z hz => by simpa only [one_mul] using hC z hz⟩

/-- An order bound gives finite type at every strictly larger nonnegative exponent. -/
theorem EntireOrderLe.finiteType_of_lt (hf : EntireOrderLe f ρ) (h : ρ < σ) (hs : 0 ≤ σ) :
    EntireFiniteType f σ := by
  obtain ⟨A,hA,hbound⟩ := hf.norm_le (sub_pos.mpr h)
  rw [add_sub_cancel] at hbound
  refine ⟨hf.1,A+1,by positivity,fun z hz => (hbound z).trans ?_⟩
  rw [add_mul, one_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hh := le_mul_of_one_le_right hA (Real.one_le_rpow hz hs)
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- For nonnegative ρ, order at most ρ is equivalent to finite type at ρ + ε
for every positive ε. -/
theorem entireOrderLe_iff_finiteType_add (hρ : 0 ≤ ρ) :
    EntireOrderLe f ρ ↔ ∀ ε : ℝ, 0 < ε → EntireFiniteType f (ρ+ε) := by
  constructor
  · exact fun hf ε hε => hf.finiteType_of_lt (lt_add_of_pos_right _ hε) (add_nonneg hρ hε.le)
  · intro h
    refine entireOrderLe_of_eventually_exp (h 1 zero_lt_one).1 (fun δ hδ => ?_)
    obtain ⟨C,_,hC⟩ := (h δ hδ).2
    exact ⟨1,C,1,le_rfl,fun z hz => by simpa only [one_mul] using hC z hz⟩

/-- For a nonnegative exponent below the exact order, every proposed type constant
fails somewhere outside the unit disk. -/
theorem exists_exp_rpow_lt_norm_of_lt_order (hf : HasFiniteOrder f) (hρ : 0 ≤ ρ)
    (h : ρ < exactOrder f) {C : ℝ} (hC : 0 ≤ C) :
    ∃ z : ℂ, 1 ≤ ‖z‖ ∧ Real.exp (C * ‖z‖^ρ) < ‖f z‖ := by
  by_contra! hn
  have ht : EntireFiniteType f ρ := ⟨(entireOrderLe_exactOrder hf).1,C,hC,hn⟩
  exact h.not_ge (exactOrder_le hρ ht.entireOrderLe)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

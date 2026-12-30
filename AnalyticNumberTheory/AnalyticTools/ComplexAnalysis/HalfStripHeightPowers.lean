import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripFamilies

/-! # Interpolating exact powers of the height on the two half-strips -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b T α β D A B : ℝ} {f : ℂ → E}

/-- For a single function, compactness supplies the missing bound on the bottom edge
after division by the interpolated power. -/
theorem exists_half_strip_bottom_bound (hab : a < b) (hT : 0 < T)
    (hf : DiffContOnCl ℂ f (upperHalfStripOpen a b T)) (α β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ‖f ((x:ℂ)+T*I)‖ ≤
      C * T ^ linearInterp a b α β x := by
  have hc := hf.continuousOn
  rw [closure_upperHalfStripOpen hab T] at hc
  have hmap : MapsTo (fun x : ℝ => (x:ℂ)+T*I) (Icc a b) (upperHalfStripClosed a b T) :=
    fun x hx => by simp [upperHalfStripClosed,hx.1,hx.2]
  have hnum := (hc.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x:ℂ)+T*I)
    (Icc a b)) hmap).norm
  have hden : Continuous (fun x => T ^ linearInterp a b α β x) :=
    (Real.continuous_const_rpow hT.ne').comp (by unfold linearInterp; fun_prop)
  have hratio := hnum.div hden.continuousOn (fun _ _ => (Real.rpow_pos_of_pos hT _).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hratio).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hT _)).mp
  exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)

/-- Above height T ≥ 1, arbitrary real powers of t on the vertical sides interpolate
to the affine exponent throughout the closed upper half-strip. -/
theorem phragmen_lindelof_upper_half_strip_rpow (hab : a < b) (hT : 1 ≤ T)
    (hf : DiffContOnCl ℂ f (upperHalfStripOpen a b T)) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ z ∈ upperHalfStripOpen a b T, ‖f z‖ ≤ A * Real.exp (B*z.im))
    (hl : ∀ t : ℝ, T ≤ t → ‖f ((a:ℂ)+t*I)‖ ≤ D * t^α)
    (hr : ∀ t : ℝ, T ≤ t → ‖f ((b:ℂ)+t*I)‖ ≤ D * t^β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ upperHalfStripClosed a b T,
      ‖f z‖ ≤ C * z.im ^ linearInterp a b α β z.re := by
  obtain ⟨C,hC,hbot⟩ := exists_half_strip_bottom_bound hab (zero_lt_one.trans_le hT) hf α β
  have h := half_strip_family_bound_iff_bottom (ι := Unit) (F := fun _ => f)
    (Q := fun _ => 1) (α := α) (β := β) hab hT (fun _ => zero_lt_one) hD
    (fun _ => hf) (fun _ => ⟨A,B,hA,hB,hg⟩)
    (fun _ t ht => by simpa using hl t ht) (fun _ t ht => by simpa using hr t ht)
  obtain ⟨M,hM,H⟩ := h.mpr ⟨C,hC,fun _ x hx => by simpa using hbot x hx⟩
  exact ⟨M,hM,fun z hz => by simpa using H () z hz⟩

/-- Below height −T, the same interpolation holds with the positive height −t.
Reflection swaps both endpoints and both exponents. -/
theorem phragmen_lindelof_lower_half_strip_rpow (hab : a < b) (hT : 1 ≤ T)
    (hf : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < -T})
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, a < z.re → z.re < b → z.im < -T → ‖f z‖ ≤ A * Real.exp (B*(-z.im)))
    (hl : ∀ t : ℝ, t ≤ -T → ‖f ((a:ℂ)+t*I)‖ ≤ D * (-t)^α)
    (hr : ∀ t : ℝ, t ≤ -T → ‖f ((b:ℂ)+t*I)‖ ≤ D * (-t)^β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im ≤ -T →
      ‖f z‖ ≤ C * (-z.im) ^ linearInterp a b α β z.re := by
  have hm : MapsTo Neg.neg (upperHalfStripOpen (-b) (-a) T)
      {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < -T} := by
    intro z hz
    simp only [mem_ofPred_eq,neg_re,neg_im]
    exact ⟨lt_neg.mp hz.2.1,neg_lt.mp hz.1,neg_lt_neg hz.2.2⟩
  have hneg (x t : ℝ) : -(((-x : ℝ):ℂ)+t*I) = (x:ℂ)+(-t:ℝ)*I := by
    push_cast
    ring
  obtain ⟨C,hC,h⟩ := phragmen_lindelof_upper_half_strip_rpow (f := fun z => f (-z))
    (α := β) (β := α) (neg_lt_neg hab) hT (hf.comp differentiable_neg.diffContOnCl hm)
    hD hA hB (fun z hz => by
      simpa using hg (-z) (hm hz).1 (hm hz).2.1 (hm hz).2.2)
    (fun t ht => by rw [hneg]; simpa using hr (-t) (neg_le_neg ht))
    (fun t ht => by rw [hneg]; simpa using hl (-t) (neg_le_neg ht))
  refine ⟨C,hC,fun z ha hb ht => ?_⟩
  have hz : -z ∈ upperHalfStripClosed (-b) (-a) T :=
    ⟨neg_le_neg hb,neg_le_neg ha,le_neg.mpr ht⟩
  simpa only [neg_neg,neg_im,neg_re,linearInterp_symm] using h (-z) hz

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

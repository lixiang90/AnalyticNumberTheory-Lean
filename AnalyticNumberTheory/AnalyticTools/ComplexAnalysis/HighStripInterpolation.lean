import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripHeightPowers

/-! # Two-sided power interpolation away from a bounded range of heights -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The two open ends of a vertical strip outside the central rectangle. -/
def highStripOpen (a b T : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ T < |z.im|}

/-- The closed ends of a vertical strip, including their horizontal and vertical edges. -/
def highStripClosed (a b T : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ T ≤ |z.im|}

/-- Shrinking the real interval and raising the cutoff restricts the open ends. -/
theorem highStripOpen_mono {a b x y T U : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hT : T ≤ U) :
    highStripOpen x y U ⊆ highStripOpen a b T :=
  fun _ hz => ⟨hx.trans_lt hz.1,hz.2.1.trans_le hy,hT.trans_lt hz.2.2⟩

/-- Shrinking the real interval and raising the cutoff restricts the closed ends. -/
theorem highStripClosed_mono {a b x y T U : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hT : T ≤ U) :
    highStripClosed x y U ⊆ highStripClosed a b T :=
  fun _ hz => ⟨hx.trans hz.1,hz.2.1.trans hy,hT.trans hz.2.2⟩

/-- For t ≥ 1 a real power is bounded by an exponential of rate equal to the
absolute value of the exponent. This also covers negative powers. -/
theorem rpow_le_exp_abs_mul_height {t : ℝ} (ht : 1 ≤ t) (γ : ℝ) :
    t ^ γ ≤ Real.exp (|γ| * t) := by
  have ht' := zero_lt_one.trans_le ht
  rw [Real.rpow_def_of_pos ht', Real.exp_le_exp, mul_comm]
  exact mul_le_mul (le_abs_self _) (by linarith [Real.log_le_sub_one_of_pos ht'])
    (Real.log_nonneg ht) (abs_nonneg _)

/-- Polynomial growth in both ends of a strip permits simultaneous interpolation
there, without any condition on the function in the central rectangle. -/
theorem phragmen_lindelof_high_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b T A D α β γ : ℝ} {f : ℂ → E} (hab : a < b) (hT : 1 ≤ T)
    (hf : DiffContOnCl ℂ f (highStripOpen a b T)) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hg : ∀ z ∈ highStripOpen a b T, ‖f z‖ ≤ A * |z.im|^γ)
    (hl : ∀ t : ℝ, T ≤ |t| → ‖f ((a:ℂ)+t*I)‖ ≤ D * |t|^α)
    (hr : ∀ t : ℝ, T ≤ |t| → ‖f ((b:ℂ)+t*I)‖ ≤ D * |t|^β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ highStripClosed a b T,
      ‖f z‖ ≤ C * |z.im| ^ linearInterp a b α β z.re := by
  have hp := zero_lt_one.trans_le hT
  have hgr (z) (hz : z ∈ highStripOpen a b T) : ‖f z‖ ≤ A * Real.exp (|γ| * |z.im|) :=
    (hg z hz).trans (mul_le_mul_of_nonneg_left
      (rpow_le_exp_abs_mul_height (hT.trans hz.2.2.le) γ) hA)
  have hu : upperHalfStripOpen a b T ⊆ highStripOpen a b T :=
    fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (le_abs_self _)⟩
  have hd : {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < -T} ⊆ highStripOpen a b T :=
    fun _ hz => ⟨hz.1,hz.2.1,(lt_neg.mp hz.2.2).trans_le (neg_le_abs _)⟩
  obtain ⟨U,hU,hup⟩ := phragmen_lindelof_upper_half_strip_rpow (α := α) (β := β) hab hT
    (hf.mono hu) hD hA (abs_nonneg γ)
    (fun z hz => by
      simpa only [abs_of_pos (hp.trans hz.2.2)] using hgr z (hu hz))
    (fun t ht => by
      simpa only [abs_of_pos (hp.trans_le ht)] using
        hl t (ht.trans (le_abs_self t)))
    (fun t ht => by
      simpa only [abs_of_pos (hp.trans_le ht)] using
        hr t (ht.trans (le_abs_self t)))
  obtain ⟨L,_,hlo⟩ := phragmen_lindelof_lower_half_strip_rpow (α := α) (β := β) hab hT
    (hf.mono hd) hD hA (abs_nonneg γ)
    (fun z hx hy ht => by
      simpa only [abs_of_neg (ht.trans (neg_neg_of_pos hp))] using
        hgr z (hd ⟨hx,hy,ht⟩))
    (fun t ht => by
      simpa only [abs_of_neg (ht.trans_lt (neg_neg_of_pos hp))] using
        hl t ((le_neg.mp ht).trans (neg_le_abs t)))
    (fun t ht => by
      simpa only [abs_of_neg (ht.trans_lt (neg_neg_of_pos hp))] using
        hr t ((le_neg.mp ht).trans (neg_le_abs t)))
  refine ⟨max U L,hU.trans (le_max_left _ _),fun z hz => ?_⟩
  have ht := hz.2.2
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    exact (hup z ⟨hz.1,hz.2.1,ht⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h _))
  · rw [abs_of_nonpos h] at ht ⊢
    exact (hlo z hz.1 hz.2.1 (le_neg.mp ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (neg_nonneg.mpr h) _))

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

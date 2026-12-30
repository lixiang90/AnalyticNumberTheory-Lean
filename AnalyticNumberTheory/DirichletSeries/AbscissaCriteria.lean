import AnalyticNumberTheory.DirichletSeries.FrequencyDensity

/-! # Characterizing the two abscissae by real-axis thresholds -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {b : EReal}

/-- A real-axis convergence and divergence test uniquely determines the
ordered abscissa, also when the threshold is infinite. -/
theorem abscissa_eq_iff_threshold :
    F.abscissa a = b ↔
      (∀ σ : ℝ, b < (σ:EReal) → F.ConvergesAt a σ) ∧
      (∀ σ : ℝ, (σ:EReal) < b → ¬ F.ConvergesAt a σ) := by
  constructor
  · rintro rfl
    exact ⟨fun _ h => convergesAt_of_abscissa_lt h, fun _ h hc => h.not_ge (abscissa_le_re hc)⟩
  · rintro ⟨hc,hd⟩
    refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun σ h => abscissa_le_re (hc σ h)) ?_
    apply le_sInf
    rintro _ ⟨σ,hσ,rfl⟩
    exact le_of_not_gt fun h => hd σ h hσ

/-- The analogous cut for absolute convergence needs no assertion at equality. -/
theorem absoluteAbscissa_eq_iff_threshold :
    F.absoluteAbscissa a = b ↔
      (∀ σ : ℝ, b < (σ:EReal) → F.AbsConvergesAt a σ) ∧
      (∀ σ : ℝ, (σ:EReal) < b → ¬ F.AbsConvergesAt a σ) := by
  constructor
  · rintro rfl
    exact ⟨fun _ h => absConvergesAt_of_absoluteAbscissa_lt h,
      fun _ h hc => h.not_ge (absoluteAbscissa_le_re hc)⟩
  · rintro ⟨hc,hd⟩
    refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun σ h =>
      absoluteAbscissa_le_re (hc σ h)) ?_
    apply le_sInf
    rintro _ ⟨σ,hσ,rfl⟩
    exact le_of_not_gt fun h => hd σ h hσ

/-- Minus infinity means ordered convergence on the entire plane. -/
theorem abscissa_eq_bot_iff :
    F.abscissa a = ⊥ ↔ ∀ s : ℂ, F.ConvergesAt a s := by
  refine ⟨fun h s => convergesAt_of_abscissa_lt (by rw [h]; exact EReal.bot_lt_coe _),
    fun h => abscissa_eq_iff_threshold.mpr ⟨fun _ _ => h _,?_⟩⟩
  exact fun _ hs => False.elim (not_lt_bot hs)

/-- Plus infinity means that no ordered sum exists anywhere. -/
theorem abscissa_eq_top_iff :
    F.abscissa a = ⊤ ↔ ∀ s : ℂ, ¬ F.ConvergesAt a s := by
  refine ⟨fun h s hc => ?_,fun h => abscissa_eq_iff_threshold.mpr
    ⟨fun _ hs => False.elim (not_top_lt hs),fun _ _ => h _⟩⟩
  exact (EReal.coe_lt_top s.re).not_ge (h ▸ abscissa_le_re hc)

/-- Minus infinity for the absolute abscissa means absolute convergence everywhere. -/
theorem absoluteAbscissa_eq_bot_iff :
    F.absoluteAbscissa a = ⊥ ↔ ∀ s : ℂ, F.AbsConvergesAt a s := by
  refine ⟨fun h s => absConvergesAt_of_absoluteAbscissa_lt (by rw [h]; exact EReal.bot_lt_coe _),
    fun h => absoluteAbscissa_eq_iff_threshold.mpr ⟨fun _ _ => h _,?_⟩⟩
  exact fun _ hs => False.elim (not_lt_bot hs)

/-- Plus infinity for the absolute abscissa means absolute convergence nowhere. -/
theorem absoluteAbscissa_eq_top_iff :
    F.absoluteAbscissa a = ⊤ ↔ ∀ s : ℂ, ¬ F.AbsConvergesAt a s := by
  refine ⟨fun h s hc => ?_,fun h => absoluteAbscissa_eq_iff_threshold.mpr
    ⟨fun _ hs => False.elim (not_top_lt hs),fun _ _ => h _⟩⟩
  exact (EReal.coe_lt_top s.re).not_ge (h ▸ absoluteAbscissa_le_re hc)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency

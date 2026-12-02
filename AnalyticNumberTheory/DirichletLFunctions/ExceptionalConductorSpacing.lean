import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion
import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion

/-! # Power gaps between exceptional primitive conductors -/

noncomputable section

open Real Complex

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Two distinct primitive real characters of moduli at least two cannot both
have a real zero within b/log(q₁q₂) of one, with one absolute b>0.
The assertion includes real zeros outside the critical strip. -/
theorem landau_two_characters_log_product :
    ∃ b : ℝ, 0<b ∧ ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂],
      2≤q₁ → 2≤q₂ → ∀ {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
      χ₁.IsPrimitive → χ₂.IsPrimitive → IsReal χ₁ → IsReal χ₂ →
      (⟨q₁,χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q)≠⟨q₂,χ₂⟩ →
      ∀ {β₁ β₂ : ℝ}, χ₁.LFunction (β₁:ℂ)=0 → χ₂.LFunction (β₂:ℂ)=0 →
      min β₁ β₂ < 1-b/Real.log ((q₁:ℝ)*q₂) := by
  obtain ⟨a,ha,H⟩ := landau_two_characters
  let b := min (a/2) (Real.log 2/2)
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0<b := lt_min (by positivity) (by positivity)
  refine ⟨b,hb,?_⟩
  intro q₁ q₂ _ _ h₁ h₂ χ₁ χ₂ hp₁ hp₂ hr₁ hr₂ hne β₁ β₂ hz₁ hz₂
  let d : ℝ := (q₁:ℝ)*q₂
  have hq₁ : (2:ℝ)≤q₁ := by exact_mod_cast h₁
  have hq₂ : (2:ℝ)≤q₂ := by exact_mod_cast h₂
  have hd : 4≤d := by dsimp only [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hq₂)]
  have hld : Real.log 2≤Real.log d := Real.log_le_log (by norm_num) (by linarith)
  have hlog : 0<Real.log d := h2.trans_le hld
  have hlog' : 0<Real.log (d+2) := Real.log_pos (by linarith)
  have hwidth : b/Real.log d≤1/2 := (div_le_iff₀ hlog).mpr (by linarith [show b≤Real.log 2/2 from min_le_right ..])
  have hL : Real.log (d+2)≤2*Real.log d := by
    have h := Real.log_le_log (by linarith : 0<d+2) (show d+2≤d^2 by nlinarith)
    simpa using h
  have hW : b/Real.log d≤a/Real.log (d+2) := by
    apply (div_le_div_iff₀ hlog hlog').mpr
    linarith only [mul_le_mul_of_nonneg_left hL hb.le,
      mul_le_mul_of_nonneg_right (show b≤a/2 from min_le_left ..) hlog.le]
  by_contra! h
  change 1-b/Real.log d≤min β₁ β₂ at h
  have H' := H hp₁ hp₂ hr₁ hr₂ (isPrimitive_ne_one hp₁ h₁) (isPrimitive_ne_one hp₂ h₂)
    hne (by linarith [h.trans (min_le_left ..)] : 0<β₁) (by linarith [h.trans (min_le_right ..)] : 0<β₂) hz₁ hz₂
  change min β₁ β₂ < 1-a/Real.log (d+2) at H'
  linarith

/-- Exceptionally close real zeros force a power gap between primitive
conductors. A single constant works for every exponent k when the individual
widths are divided by k+1. In particular k=2 gives a quadratic gap. -/
theorem exceptional_conductors_power_gap :
    ∃ b : ℝ, 0<b ∧ ∀ (k : ℕ) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂],
      2≤q₁ → q₁<q₂ → ∀ {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
      χ₁.IsPrimitive → χ₂.IsPrimitive → IsReal χ₁ → IsReal χ₂ →
      ∀ {β₁ β₂ : ℝ}, χ₁.LFunction (β₁:ℂ)=0 → χ₂.LFunction (β₂:ℂ)=0 →
      1-b/(((k:ℝ)+1)*Real.log q₁)≤β₁ → 1-b/(((k:ℝ)+1)*Real.log q₂)≤β₂ →
      q₁^k<q₂ := by
  obtain ⟨b,hb,H⟩ := landau_two_characters_log_product
  refine ⟨b,hb,?_⟩
  intro k q₁ q₂ _ _ h₁ hlt χ₁ χ₂ hp₁ hp₂ hr₁ hr₂ β₁ β₂ hz₁ hz₂ hl₁ hl₂
  have h₂ := h₁.trans hlt.le
  have hq₁ : (1:ℝ)<q₁ := by exact_mod_cast (by omega : 1<q₁)
  have hq₂ : (q₁:ℝ)<q₂ := by exact_mod_cast hlt
  have hlog₁ := Real.log_pos hq₁
  have hlog₂ := Real.log_le_log (by linarith : 0<(q₁:ℝ)) hq₂.le
  have hk : 0<(k:ℝ)+1 := by positivity
  have hne : (⟨q₁,χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q)≠⟨q₂,χ₂⟩ :=
    fun he => hlt.ne (congrArg Sigma.fst he)
  have H' := H h₁ h₂ hp₁ hp₂ hr₁ hr₂ hne hz₁ hz₂
  rw [Real.log_mul (by positivity) (by positivity)] at H'
  by_contra! hs
  have hreal : (q₂:ℝ)≤(q₁:ℝ)^k := by exact_mod_cast hs
  have hsr := Real.log_le_log (by linarith : 0<(q₂:ℝ)) hreal
  rw [Real.log_pow] at hsr
  have hW := div_le_div_of_nonneg_left hb.le (show 0<Real.log q₁+Real.log q₂ by linarith)
    (show Real.log q₁+Real.log q₂≤((k:ℝ)+1)*Real.log q₁ by linarith)
  have hw' := div_le_div_of_nonneg_left hb.le (mul_pos hk hlog₁) (mul_le_mul_of_nonneg_left hlog₂ hk.le)
  exact H'.not_ge (le_min (by linarith) (by linarith))

end AnalyticNumberTheory.DirichletLFunctions

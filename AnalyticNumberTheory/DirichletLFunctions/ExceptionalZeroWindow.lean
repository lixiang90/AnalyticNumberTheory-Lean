import AnalyticNumberTheory.DirichletLFunctions.NearOneZeroWindow
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # The exceptional zero in the near-one window -/

noncomputable section

open Complex Real Finset
namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Membership in the near-one window controls the horizontal distance. -/
theorem one_sub_re_le_of_nearOneZeroWindow {δ : ℝ} {ρ : CriticalStripZerosL χ}
    (hρ : ρ∈nearOneZeroWindow χ δ) : 1-(ρ:ℂ).re≤δ := by
  have h := (le_abs_self ((1-(ρ:ℂ)).re)).trans (Complex.abs_re_le_norm (1-(ρ:ℂ)))
  rw [Complex.sub_re,Complex.one_re] at h
  exact h.trans (mem_filter.mp hρ).2

/-- A real critical-strip zero belongs to the near-one window precisely
when it belongs to the corresponding closed real interval. -/
theorem real_zero_mem_nearOneZeroWindow {β δ : ℝ} (hβ : 0<β) (hβ' : β<1) (hz : χ.LFunction (β:ℂ)=0) :
    (⟨(β:ℂ),hβ,hβ',hz⟩ : CriticalStripZerosL χ)∈nearOneZeroWindow χ δ ↔ 1-δ≤β := by
  rw [nearOneZeroWindow,mem_filter]
  have hm : (⟨(β:ℂ),hβ,hβ',hz⟩ : CriticalStripZerosL χ)∈characterZeroWindow χ 0 1 :=
    mem_characterZeroWindow.mpr (by simp)
  simp only [hm,true_and]
  change ‖1-(β:ℂ)‖≤δ ↔ _
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hβ'.le)]
  constructor <;> intro h <;> linarith

/-- With an absolute logarithmic radius, the window is empty or consists
of one simple real zero of a nonprincipal real character. -/
theorem exceptional_zero_window_classification :
    ∃ a : ℝ, 0<a ∧ a≤1/2 ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      let S := nearOneZeroWindow χ (a/Real.log (3*(q:ℝ)))
      S.card≤1 ∧ ∀ ρ∈S, IsReal χ ∧ χ≠1 ∧ (ρ:ℂ).im=0 ∧ analyticOrderNatAt χ.LFunction (ρ:ℂ)=1 := by
  classical
  obtain ⟨b,hb,HB⟩ := zeroFreeRegion
  let a := min b (1/2)
  have ha : 0<a := lt_min hb (by norm_num)
  have hab : a≤b := min_le_left .. 
  refine ⟨a,ha,min_le_right ..,?_⟩
  intro q _ χ S
  let δ := a/Real.log (3*(q:ℝ))
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have h₃ : 0<Real.log (3*(q:ℝ)) := Real.log_pos (by linarith)
  have hwidth {t : ℝ} (ht : |t|≤1) : δ≤b/Real.log ((q:ℝ)*(|t|+2)) := by
    have hpos := Real.log_pos (show (1:ℝ)<q*(|t|+2) by nlinarith only [hq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg t)])
    apply div_le_div₀ hb.le hab hpos
    apply Real.log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) q)]
  have hdata (ρ : CriticalStripZerosL χ) (hρ : ρ∈S) :
      IsReal χ ∧ χ≠1 ∧ (ρ:ℂ).im=0 ∧ analyticOrderNatAt χ.LFunction (ρ:ℂ)=1 ∧
        ∀ β : ℝ, 1-δ≤β → χ.LFunction (β:ℂ)=0 → β=(ρ:ℂ).re := by
    have him := mem_characterZeroWindow.mp (mem_filter.mp hρ).1
    rw [sub_zero] at him
    have hgap : 1-(ρ:ℂ).re≤δ := one_sub_re_le_of_nearOneZeroWindow hρ
    have hw := hwidth him
    have hne : (ρ:ℂ)≠1 := fun e => lt_irrefl (1:ℝ) (by simpa only [e,Complex.one_re] using ρ.property.2.1)
    obtain ⟨hr,hn,hi,_,hm,HU⟩ := HB χ (ρ:ℂ) (.inr hne) (by linarith only [hgap,hw]) ρ.property.2.2
    refine ⟨hr,hn,hi,hm,fun β hβ hβz => HU β ?_ hβz⟩
    have h0 := hwidth (t:=0) (by norm_num)
    rw [abs_zero,zero_add,mul_comm (q:ℝ)] at h0
    linarith only [hβ,h0]
  refine ⟨card_le_one.mpr ?_,fun ρ hρ => ⟨(hdata ρ hρ).1,(hdata ρ hρ).2.1,(hdata ρ hρ).2.2.1,(hdata ρ hρ).2.2.2.1⟩⟩
  intro ρ hρ τ hτ
  obtain ⟨_,_,hi,_,HU⟩ := hdata ρ hρ
  have ht := (hdata τ hτ).2.2.1
  have he : (((τ:ℂ).re:ℝ):ℂ)=(τ:ℂ) := Complex.ext (by simp) (by simpa using ht.symm)
  have hgap : 1-(τ:ℂ).re≤δ := one_sub_re_le_of_nearOneZeroWindow hτ
  have hsame := HU (τ:ℂ).re (by linarith) (by rw [he]; exact τ.property.2.2)
  exact Subtype.ext (Complex.ext hsame.symm (hi.trans ht.symm))

end AnalyticNumberTheory.DirichletLFunctions

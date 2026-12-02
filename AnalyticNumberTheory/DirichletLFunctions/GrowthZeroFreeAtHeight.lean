import AnalyticNumberTheory.DirichletLFunctions.GrowthProfileDisks
import AnalyticNumberTheory.DirichletLFunctions.DiskZeroCriterion

/-! # A zero-free region at large height from primitive strip growth -/

noncomputable section

open Complex Real Filter
namespace AnalyticNumberTheory.DirichletLFunctions

/-- For every primitive growth profile, a single starting height works for
all moduli and all characters. The explicit high-ordinate numerator is 1/64000. -/
theorem high_zero_free_of_primitive_strip_growth {φ θ : ℕ → ℝ → ℝ} (H : PrimitiveStripGrowth φ θ) :
    ∃ T₀ : ℝ, 4≤T₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      T₀≤|s.im| → 1-(1/64000)/stripGrowthDenom φ θ q |s.im|≤s.re → χ.LFunction s≠0 := by
  obtain ⟨F₀,hF₀,HD⟩ := LFunction_disks_of_primitive_strip_growth H
  obtain ⟨C,hC,HP⟩ := neg_logDeriv_riemannZeta_real_le
  obtain ⟨V,hV⟩ := eventually_atTop.mp (H.exponent_tendsto.eventually_ge_atTop (max F₀ (30*C)))
  refine ⟨max 4 V,le_max_left ..,?_⟩
  intro q _ χ s ht hs
  let T := |s.im|
  let F := φ q (2*T+1)
  let w := θ q (2*T+1)
  let Q := Real.log (2*(q:ℝ))
  let D := stripGrowthDenom φ θ q T
  let h := (1/6400)/D
  have hT : 4≤T := (le_max_left ..).trans ht
  have hF' := (hV T ((le_max_right ..).trans ht)).trans (H.exponent_mono (q:=q) (by norm_num : 0<1)
    (NeZero.pos q) (abs_nonneg s.im) (by change T≤2*T+1; linarith))
  have hF : F₀≤F := (le_max_left ..).trans hF'
  have hFC : 30*C≤F := (le_max_right ..).trans hF'
  have hw : 0<w := H.width_pos (NeZero.pos q) (by change 0≤2*T+1; linarith)
  have hw₁ : w≤1 := H.width_le_one (NeZero.pos q) (by change 0≤2*T+1; linarith)
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hQ : 0≤Q := Real.log_nonneg (by linarith : (1:ℝ)≤2*q)
  have hD' : F≤D := by
    change F≤F/w+Q
    have hf := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right (zero_le_one.trans (hF₀.trans hF)) hw₁)
    linarith only [hf,hQ]
  have hD : 0<D := zero_lt_one.trans_le (hF₀.trans (hF.trans hD'))
  have hden : w*D=F+w*Q := by change w*(F/w+Q)=F+w*Q; field_simp <;> ring
  have hh : 0<h := div_pos (by norm_num) hD
  have hR : 0<w/4 := by positivity
  have hhR : h≤(w/4)/4 := by
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hF₀,hF,hden,mul_nonneg hw.le hQ]
  have ht₂ : |2*s.im|=2*T := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := HD χ hT hF (le_rfl : T≤T) (by change T≤2*T; linarith)
  have h₂ := HD (χ^2) hT hF (y:=2*s.im) (by rw [ht₂]; linarith) ht₂.le
  have htne : s.im≠0 := by intro he; change 4≤|s.im| at hT; rw [he,abs_zero] at hT; linarith
  have hp := HP (1+h) ⟨by linarith,by linarith only [hhR,hw₁]⟩
  rw [add_sub_cancel_left] at hp
  have hC' : 3*C*h≤1/10 := by
    dsimp only [h]
    rw [←mul_div_assoc,div_le_iff₀ hD]
    linarith only [hFC,hD',hC]
  have hM : (20/(w/4)*Real.log (Real.exp (8*(F+w*Q))))*h≤1/10 := by
    rw [Real.log_exp,←hden]
    dsimp only [h]
    apply le_of_eq
    field_simp [hw.ne',hD.ne'] <;> ring
  have hz := LFunction_zero_free_of_disk_bounds χ (β:=s.re) htne hh hR hhR h₁ h₂ hp hC' hM
    (by change 1-(1/64000)/D≤s.re at hs; change 1-((1/6400)/D)/10≤s.re; convert hs using 1 <;> ring)
  simpa only [Complex.re_add_im] using hz

end AnalyticNumberTheory.DirichletLFunctions

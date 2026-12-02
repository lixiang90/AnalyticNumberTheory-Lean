import AnalyticNumberTheory.PrimeDistribution.SelbergLogZetaBounds
import AnalyticNumberTheory.RiemannZeta.ZeroEnumeration

/-! # Comparing Selberg ordinate windows at neighboring heights -/

noncomputable section

open Finset Set Filter
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- If a positive-radius window contains no zero at its central height, RH
makes the entire horizontal ray from the critical line regular. -/
theorem riemannZeta_ne_zero_of_ordinate_window_avoiding (hRH : RiemannHypothesisProp)
    (Z : ZetaZeroEnumeration) {σ t d : ℝ} (hs : 1/2 ≤ σ) (hd : 0 < d)
    (havoids : ∀ n ∈ Z.ordinateWindow t d, t ≠ (Z.zero n).im) :
    riemannZeta ((σ : ℂ)+(t : ℂ)*Complex.I) ≠ 0 := by
  apply riemannZeta_ne_zero_right_of_regular hRH (σ := 1/2) le_rfl _ hs
  intro hzero
  have hz : ((1/2 : ℝ) : ℂ)+(t : ℂ)*Complex.I ∈ CriticalStripZeros := mem_criticalStripZeros.mpr
    ⟨hzero, by norm_num, by norm_num⟩
  rw [← Z.range_zero] at hz
  obtain ⟨n, hn⟩ := hz
  have he : (Z.zero n).im=t := by rw [hn]; simp
  exact havoids n (Z.mem_ordinateWindow.mpr (by rw [he, sub_self, abs_zero]; exact hd)) he.symm

/-- All windows of radius d = 1/(4u) centered between T and T+d fit in a fixed
window of radius 2d. Its zero count and the Selberg height condition are uniform
in that whole interval for either sign of T. -/
theorem selberg_window_bounds_on_short_interval (hRH : RiemannHypothesisProp) :
    ∃ B > 0, ∀ (Z : ZetaZeroEnumeration) {T u : ℝ}, 8 ≤ |T| → 4 ≤ u →
      Real.exp (4*u) ≤ Real.log (|T|-1) →
      let d := (2/u)/8
      ∀ t ∈ Icc T (T+d), 4 ≤ |t| ∧ Real.exp (4*u) ≤ Real.log |t| ∧ 1 ≤ Real.log |t|/u ∧
        ((Z.ordinateWindow T (2*d)).card : ℝ) ≤ B*(Real.log |t|/u) ∧
        Z.ordinateWindow t d ⊆ Z.ordinateWindow T (2*d) := by
  obtain ⟨B, hB, HB⟩ := selberg_horizontalLogZeta_and_window_le hRH
  refine ⟨4*B, by positivity, ?_⟩
  intro Z T u hT hu he
  let d := (2/u)/8
  have hu₀ : 0 < u := by linarith
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₁ : d ≤ 1 := by
    dsimp only [d]
    linarith [(div_le_one hu₀).mpr (show 2 ≤ u by linarith)]
  have hδ : (2/(u/2))/8 = 2*d := by dsimp only [d]; ring
  have heT : Real.exp (4*(u/2)) ≤ Real.log |T| := (Real.exp_le_exp.mpr (by linarith)).trans
    (he.trans (Real.log_le_log (by linarith) (by linarith)))
  have hcard := (HB Z (show 4 ≤ |T| by linarith) (show 2 ≤ u/2 by linarith) heT).1
  rw [hδ] at hcard
  dsimp only
  intro t ht
  change t ∈ Icc T (T+d) at ht
  have hdist : |t-T| ≤ d := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hab := abs_sub_abs_le_abs_sub T t
  rw [abs_sub_comm T t] at hab
  have ht₄ : 4 ≤ |t| := by linarith
  have hscale := he.trans (Real.log_le_log (by linarith) (by linarith : |T|-1 ≤ |t|))
  have hR : 1 ≤ Real.log |t|/u := (one_le_div hu₀).mpr (by linarith [Real.add_one_le_exp (4*u)])
  have hcomp : Real.log |T| ≤ 2*Real.log |t| := by
    have hT₂ : |T| ≤ |t|^2 := by nlinarith [sq_nonneg (|t|-1)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |T|) hT₂
  refine ⟨ht₄, hscale, hR, ?_, ?_⟩
  · calc
      _ ≤ B*(Real.log |T|/(u/2)) := hcard
      _ ≤ B*((2*Real.log |t|)/(u/2)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcomp (by positivity)) hB.le
      _ = _ := by ring
  · intro n hn
    apply Z.mem_ordinateWindow.mpr
    have hg : |(Z.zero n).im-t| < d := Z.mem_ordinateWindow.mp hn
    have hh := abs_sub_le (Z.zero n).im t T
    change |(Z.zero n).im-T| < 2*d
    linarith

/-- At every sufficiently large height in absolute value, the canonical choice
u = (log log (|T|−1))/4 gives a short interval inside [T,T+1] and replaces
log |t| / u by at most eight times log |t| / log log |t| uniformly on it. -/
theorem exists_inverse_loglog_ordinate_cutoff :
    ∃ T₀ > 0, ∀ T : ℝ, T₀ ≤ |T| → 8 ≤ |T| ∧
      ∃ u : ℝ, 4 ≤ u ∧ Real.exp (4*u) = Real.log (|T|-1) ∧ (2/u)/8 ≤ 1 ∧
        ∀ t ∈ Icc T (T+1), 4 ≤ |t| ∧
          Real.log |t|/u ≤ 8*(Real.log |t|/Real.log (Real.log |t|)) := by
  obtain ⟨U, hU⟩ := tendsto_atTop_atTop.mp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) 16
  refine ⟨max 8 (U+1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro T hT
  let m := Real.log (Real.log (|T|-1))
  let u := m/4
  have h₈ : 8 ≤ |T| := (le_max_left _ _).trans hT
  have hm : 16 ≤ m := hU _ (by linarith [(le_max_right 8 (U+1)).trans hT] : U ≤ |T|-1)
  have hm₀ : 0 < m := by linarith
  have hu : 4 ≤ u := by dsimp only [u]; linarith
  have hu₀ : 0 < u := by linarith
  have hℓ : 0 < Real.log (|T|-1) := Real.log_pos (by linarith)
  refine ⟨h₈, u, hu, ?_, ?_, ?_⟩
  · rw [show 4*u=m by dsimp only [u]; ring, Real.exp_log hℓ]
  · linarith [(div_le_one hu₀).mpr (show 2 ≤ u by linarith)]
  intro t ht
  have hd : |t-T| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha := abs_sub_abs_le_abs_sub t T
  have ha' := abs_sub_abs_le_abs_sub T t
  rw [abs_sub_comm T t] at ha'
  have ht₄ : 4 ≤ |t| := by linarith
  have hlog₁ : 1 < Real.log |t| := (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith))
  have hlog₀ := zero_lt_one.trans hlog₁
  have hmt := Real.log_pos hlog₁
  have ht₂ : |t| ≤ (|T|-1)^2 := by nlinarith [sq_nonneg (|T|-3)]
  have hcomp : Real.log |t| ≤ 2*Real.log (|T|-1) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |t|) ht₂
  have hcomp' := Real.log_le_log hlog₀ hcomp
  rw [Real.log_mul (by norm_num) hℓ.ne'] at hcomp'
  have hmt' : Real.log (Real.log |t|) ≤ 2*m := by
    change Real.log (Real.log |t|) ≤ Real.log 2+m at hcomp'
    linarith only [hcomp', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), hm]
  refine ⟨ht₄, ?_⟩
  calc
    _ = (4*Real.log |t|)/m := by dsimp only [u]; ring
    _ ≤ (8*Real.log |t|)/Real.log (Real.log |t|) := (div_le_div_iff₀ hm₀ hmt).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hmt' hlog₀.le])
    _ = _ := by ring

end AnalyticNumberTheory.PrimeDistribution

import AnalyticNumberTheory.RiemannZeta.VinogradovKorobov
import AnalyticNumberTheory.RiemannZeta.LogDerivativeDiskScale
import AnalyticNumberTheory.DirichletLFunctions.CompletionLogDerivative

/-! # A sublogarithmic bound for the logarithmic derivative of zeta -/

noncomputable section

open Complex Real Filter Metric
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

/-- At both signs of a sufficiently large height, the disk centered h to
the right of the one-line with radius 2h is zero-free. Its normalized zeta
function is bounded by the fourth power of the logarithm of the height. -/
theorem eventually_zeta_logDerivative_disk :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| = T →
      let h := logDerivativeDiskScale T
      let c := zetaZeroDiskCenter h t
      ∀ w ∈ closedBall c (2*h), w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖riemannZeta w / riemannZeta c‖ ≤ (Real.log T)^4 := by
  obtain ⟨d,hd,hzero⟩ := vinogradovKorobov_zero_free
  obtain ⟨U,hU⟩ := eventually_atTop.mp hzero
  obtain ⟨K,hK,D,hD,hgrowth⟩ := vinogradovKorobov_strip_growth
  filter_upwards [eventually_logDerivativeDiskScale hd,eventually_ge_atTop (2*U),
    Real.tendsto_log_atTop.eventually_ge_atTop (3*D*Real.exp (2*K))] with T H hU' hbig
  let L := Real.log T
  let l := Real.log L
  let h := logDerivativeDiskScale T
  obtain ⟨hT,hL,hl,hh,hh',hg,hwidth⟩ := H
  change 4 ≤ L at hL
  change 1 ≤ l at hl
  change 0 < h at hh
  change h ≤ 1/4 at hh'
  change h^(3/2:ℝ)*L ≤ 1 at hg
  change 3*D*Real.exp (2*K) ≤ L at hbig
  have hLp : 0 < L := by linarith
  intro t ht
  let c := zetaZeroDiskCenter h t
  have hcr : c.re=1+h := by simp [c,zetaZeroDiskCenter]
  have hci : c.im=t := by simp [c,zetaZeroDiskCenter]
  have hc : h/2 ≤ ‖riemannZeta c‖ := by
    have hc₀ := norm_riemannZeta_ge_of_one_lt_re (σ:=1+h) (by linarith) t
    change (1+h-1)/(1+h) ≤ ‖riemannZeta c‖ at hc₀
    rw [show 1+h-1=h by ring] at hc₀
    exact (div_le_div_of_nonneg_left hh.le (by linarith) (by linarith)).trans hc₀
  change ∀ w ∈ closedBall c (2*h), w ≠ 1 ∧ riemannZeta w ≠ 0 ∧ ‖riemannZeta w / riemannZeta c‖ ≤ L^4
  intro w hw
  have hw' : ‖w-c‖ ≤ 2*h := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have hwr := (Complex.abs_re_le_norm (w-c)).trans hw'
  have hwi := (Complex.abs_im_le_norm (w-c)).trans hw'
  rw [sub_re,hcr] at hwr
  rw [sub_im,hci] at hwi
  have hr : 1-h ≤ w.re := by linarith only [(abs_le.mp hwr).1]
  have ht₁ := abs_sub_abs_le_abs_sub w.im t
  have ht₂ := abs_sub_abs_le_abs_sub t w.im
  rw [abs_sub_comm t w.im] at ht₂
  rw [ht] at ht₁ ht₂
  have hlow : T/2 ≤ |w.im| := by linarith
  have hhigh : |w.im| ≤ 2*T := by linarith
  have hwT : 16 ≤ |w.im| := by linarith
  obtain ⟨hden,hfit⟩ := hwidth |w.im| hlow hhigh
  have hfit' : h ≤ d/vinogradovKorobovDenom |w.im| := (le_div_iff₀ hden).mpr hfit
  have hn := hU U le_rfl w.re w.im (by linarith) (by linarith only [hr,hfit'])
  rw [Complex.re_add_im] at hn
  refine ⟨fun he => by rw [he,one_im,abs_zero] at hwT; linarith,hn,?_⟩
  have hlog := Real.log_le_log (by linarith : 0 < |w.im|) (show |w.im| ≤ T^2 by nlinarith)
  rw [Real.log_pow] at hlog
  change Real.log |w.im| ≤ 2*L at hlog
  have hp : K*h^(3/2:ℝ)*Real.log |w.im| ≤ 2*K := by
    have hb := mul_le_mul_of_nonneg_left hlog (show 0 ≤ K*h^(3/2:ℝ) by positivity)
    have hc' := mul_le_mul_of_nonneg_left hg hK.le
    linarith only [hb,hc']
  have hwζ : ‖riemannZeta w‖ ≤ L^2 := by
    apply (hgrowth w h hh.le hh' hr hwT).trans
    calc
      _ ≤ D*(3*L)*Real.exp (2*K) := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith only [hlog,hL]) hD.le)
        (Real.exp_le_exp.mpr hp) (Real.exp_pos _).le (by positivity)
      _ = (3*D*Real.exp (2*K))*L := by ring
      _ ≤ L^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hbig hLp.le
  have hscale : (2:ℝ)/h ≤ L^2 := by
    change 2/(l^2/L) ≤ L^2
    rw [div_div_eq_mul_div,div_le_iff₀ (by positivity : 0 < l^2)]
    have h1 : 1 ≤ l^2 := one_le_pow₀ hl
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_nonneg hLp.le (by linarith : 0≤L-2)]
  rw [norm_div]
  calc
    _ ≤ L^2/(h/2) := div_le_div₀ (sq_nonneg L) hwζ (by positivity) hc
    _ = L^2*(2/h) := by ring
    _ ≤ L^2*L^2 := mul_le_mul_of_nonneg_left hscale (sq_nonneg L)
    _ = _ := by ring

/-- Uniformly on the full closed half-plane σ ≥ 1, and for all sufficiently
large |t|, the logarithmic derivative is O(log |t| / log log |t|). -/
theorem norm_logDeriv_riemannZeta_high_le_log_div_loglog :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im|=T → 1 ≤ s.re →
      ‖logDeriv riemannZeta s‖ ≤ A * Real.log T / Real.log (Real.log T) := by
  obtain ⟨C,hC,HC⟩ := DirichletLFunctions.norm_logDeriv_LFunction_re_gt_one_le
  obtain ⟨C₂,hC₂,HC₂⟩ := DirichletLFunctions.norm_logDeriv_LFunction_re_ge_two
  let A := 25+C+C₂
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [eventually_zeta_logDerivative_disk,eventually_logDerivativeDiskScale (by norm_num : (0:ℝ)<1)]
    with T hd H s ht hs
  let L := Real.log T
  let l := Real.log L
  let h := logDerivativeDiskScale T
  let c := zetaZeroDiskCenter h s.im
  obtain ⟨_,hL,hl,hh,_,_,_⟩ := H
  change 4 ≤ L at hL
  change 1 ≤ l at hl
  change 0 < h at hh
  have hLp : 0 < L := by linarith
  have hlp : 0 < l := by linarith
  have hratio : 1 ≤ L/l := (le_div_iff₀ hlp).mpr (by dsimp only [l]; linarith [Real.log_le_sub_one_of_pos hLp])
  have hA : 24 ≤ A := by dsimp only [A]; linarith
  change _ ≤ A*L/l
  by_cases hnear : s.re ≤ 1+2*h
  · have hdisc := hd s.im ht
    change ∀ w ∈ closedBall c (2*h), w ≠ 1 ∧ riemannZeta w ≠ 0 ∧ ‖riemannZeta w / riemannZeta c‖ ≤ L^4 at hdisc
    have hmem : s ∈ closedBall c h := by
      have he : s-c=((s.re-(1+h):ℝ):ℂ) := by apply Complex.ext <;> simp [c,zetaZeroDiskCenter]
      rw [mem_closedBall,dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    have H' := landau_logDeriv_le_of_ne_zero (z₀:=c) (z:=s) (r:=h) (R:=2*h) (M:=L^4)
      hh.le (by linarith) (fun w hw => (differentiableAt_riemannZeta (hdisc w (ball_subset_closedBall hw)).1).differentiableWithinAt)
      (fun w hw => (hdisc w (ball_subset_closedBall hw)).2.1)
      (fun w hw => (hdisc w (ball_subset_closedBall hw)).2.2) hmem
    apply H'.trans
    calc
      _ = 24*L/l := by
        rw [Real.log_pow]
        change 2*(2*h+h)/(2*h-h)^2*(4*l)=24*L/l
        change 2*(2*(l^2/L)+l^2/L)/(2*(l^2/L)-l^2/L)^2*(4*l)=24*L/l
        field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hLp.le) hlp.le
  · have hu : 0 < s.re-1 := by linarith
    have hinv : 1/(s.re-1) ≤ L/l := by
      have hle : h ≤ s.re-1 := by linarith
      calc
        _ ≤ 1/h := div_le_div_of_nonneg_left zero_le_one hh hle
        _ = L/l^2 := by dsimp only [h,logDerivativeDiskScale,L,l]; field_simp
        _ ≤ L/l := div_le_div_of_nonneg_left hLp.le hlp (by nlinarith [mul_nonneg hlp.le (by linarith : 0≤l-1)])
    by_cases h₂ : 2 ≤ s.re
    · have hb := HC₂ (1 : DirichletCharacter ℂ 1) s h₂
      rw [DirichletCharacter.LFunction_modOne_eq] at hb
      apply hb.trans
      rw [mul_div_assoc]
      apply (le_mul_of_one_le_right hC₂.le hratio).trans
      exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity)
    · have hb := HC (1 : DirichletCharacter ℂ 1) s (by linarith) (le_of_not_ge h₂)
      rw [DirichletCharacter.LFunction_modOne_eq] at hb
      apply hb.trans
      rw [mul_div_assoc]
      have hC' := le_mul_of_one_le_right hC.le hratio
      have hcoef : 1+C ≤ A := by dsimp [A]; linarith
      linarith only [hinv,hC',mul_le_mul_of_nonneg_right hcoef (show 0≤L/l by positivity)]

end AnalyticNumberTheory.RiemannZeta

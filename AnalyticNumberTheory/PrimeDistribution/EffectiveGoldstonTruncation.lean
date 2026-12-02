import AnalyticNumberTheory.PrimeDistribution.LinearZeroTruncation

/-! # A truncated explicit formula with numerical error coefficients under RH

The forward and backward linear averages give the same error around the finite zero sum.
The closed disk of this radius also contains ψ(x) because its intersection with the
real line is an interval. The balancing step h=x/T is valid even when h is smaller than one.
-/

noncomputable section

open Complex Finset Filter Set
open scoped Classical Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- For sufficiently large T, all nonzero real steps with |h|≤x/2 and |h|T≤x
admit this uniform two-term error. Both endpoint conventions for the zero sum are allowed. -/
theorem eventually_linearMangoldtSlope_truncation_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset CriticalStripZeros) {x h : ℝ},
      3 ≤ x → 0 < |h| → |h| ≤ x/2 → |h| *T ≤ x → S ⊆ criticalStripZerosUpTo T →
      (∀ z : CriticalStripZeros, z ∉ S → T ≤ |(z:ℂ).im|) →
      ‖(linearMangoldtSlope x h : ℂ)-((x : ℂ)+(h : ℂ)/2-sharpZeroSumOn x S)‖ <
        x*Real.sqrt x*Real.log T/(|h| *T) + |h| *T*Real.log T/(3*Real.sqrt x) := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  filter_upwards [eventually_linear_zero_sum_sub_sharp_le_of_rh hRH, eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 100] with T hcut hT hL
  intro S x h hx hh hs hw hsub homit
  let N := ∑' n, linearPoleSlope (Z.zero n) x h
  let V := |h| *T*Real.log T/Real.sqrt x
  let U := x*Real.sqrt x*Real.log T/(|h| *T)
  have hx₀ : 0 < x := by linarith
  have hT₀ : 0 < T := by linarith
  have hr : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hU : 100 ≤ U := by
    have hl : 100 ≤ Real.sqrt x*Real.log T := by nlinarith only [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ Real.log T), hL]
    apply hl.trans
    dsimp only [U]
    apply (le_div_iff₀ (mul_pos hh hT₀)).mpr
    calc
      _ ≤ (Real.sqrt x*Real.log T)*x := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hzero : ‖N-sharpZeroSumOn x S‖ ≤ (13/40)*V+(39/40)*U := hcut Z S hx hh hs hsub homit
  have he := norm_linearMangoldtSlope_remainder_lt Z (by linarith : 3/2 ≤ x)
    (by linarith [neg_abs_le h] : 3/2 ≤ x+h) (abs_pos.mp hh)
  change ‖(linearMangoldtSlope x h : ℂ)-((x : ℂ)+(h : ℂ)/2-N)‖ < 5/2 at he
  rw [show (linearMangoldtSlope x h : ℂ)-((x : ℂ)+(h : ℂ)/2-sharpZeroSumOn x S) =
    ((linearMangoldtSlope x h : ℂ)-((x : ℂ)+(h : ℂ)/2-N))-(N-sharpZeroSumOn x S) by ring]
  apply (norm_sub_le ..).trans_lt
  rw [show |h| *T*Real.log T/(3*Real.sqrt x) = V/3 by dsimp only [V]; ring]
  change _ < U+V/3
  linarith only [he,hzero,hV,hU]

/-- The inclusive Chebyshev count lies within h/2 plus the two zero errors, uniformly
at integers and prime powers. There is no lower bound on the positive step h. -/
theorem eventually_psi_truncation_linear_step_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset CriticalStripZeros) {x h : ℝ},
      3 ≤ x → 0 < h → h ≤ x/2 → h*T ≤ x → S ⊆ criticalStripZerosUpTo T →
      (∀ z : CriticalStripZeros, z ∉ S → T ≤ |(z:ℂ).im|) →
      ‖(Chebyshev.psi x : ℂ)-(x : ℂ)+sharpZeroSumOn x S‖ <
        h/2 + x*Real.sqrt x*Real.log T/(h*T) + h*T*Real.log T/(3*Real.sqrt x) := by
  filter_upwards [eventually_linearMangoldtSlope_truncation_of_rh hRH] with T hcut
  intro S x h hx hh hs hw hsub homit
  let center := (x : ℂ)-sharpZeroSumOn x S
  let err := x*Real.sqrt x*Real.log T/(h*T) + h*T*Real.log T/(3*Real.sqrt x)
  let R := h/2+err
  have hstep (k : ℝ) (hk : |k| = h) : (linearMangoldtSlope x k : ℂ) ∈ Metric.ball center R := by
    have H := hcut S (h:=k) hx (hk ▸ hh) (hk ▸ hs) (hk ▸ hw) hsub homit
    rw [hk] at H
    rw [Metric.mem_ball, dist_eq_norm]
    have he : (linearMangoldtSlope x k : ℂ)-center =
        ((linearMangoldtSlope x k : ℂ)-((x : ℂ)+(k : ℂ)/2-sharpZeroSumOn x S)) + (k:ℂ)/2 := by
      dsimp only [center]; ring
    rw [he]
    apply (norm_add_le ..).trans_lt
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, hk]
    change _+h/2 < h/2+err
    linarith only [show _ < err from H]
  have hconv : Convex ℝ (Complex.ofRealCLM.toLinearMap ⁻¹' Metric.ball center R) :=
    (convex_ball center R).linear_preimage _
  have hb := linearMangoldtSlope_brackets x hh.le
  have hpsi := hconv.ordConnected.out (x := linearMangoldtSlope x (-h)) (y := linearMangoldtSlope x h)
    (hstep (-h) ((abs_neg h).trans (abs_of_pos hh))) (hstep h (abs_of_pos hh)) hb
  change (Chebyshev.psi x : ℂ) ∈ Metric.ball center R at hpsi
  rw [Metric.mem_ball, dist_eq_norm] at hpsi
  rw [show (Chebyshev.psi x : ℂ)-(x : ℂ)+sharpZeroSumOn x S = (Chebyshev.psi x : ℂ)-center by dsimp [center]; ring]
  exact hpsi.trans_eq (by dsimp [R,err]; ring)

/-- With the balanced step x/T, the coefficients of x/T and √x log T are explicitly
1/2 and 4/3. One height threshold works for every real x ≥ 3, and the cut may split
the zeros exactly at T. -/
theorem eventually_goldston_truncation_explicit_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset CriticalStripZeros) {x : ℝ}, 3 ≤ x →
      S ⊆ criticalStripZerosUpTo T → (∀ z : CriticalStripZeros, z ∉ S → T ≤ |(z:ℂ).im|) →
      ‖(Chebyshev.psi x : ℂ)-(x : ℂ)+sharpZeroSumOn x S‖ <
        x/(2*T)+(4/3)*Real.sqrt x*Real.log T := by
  filter_upwards [eventually_psi_truncation_linear_step_of_rh hRH, eventually_ge_atTop (2:ℝ)] with T hcut hT
  intro S x hx hsub homit
  have hx₀ : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr hx₀
  have hT₀ : 0 < T := by linarith
  have hw : x/T*T = x := div_mul_cancel₀ _ hT₀.ne'
  have H := hcut S hx (div_pos hx₀ hT₀) (div_le_div_of_nonneg_left hx₀.le two_pos hT) hw.le hsub homit
  apply H.trans_eq
  rw [hw]
  field_simp [hx₀.ne', hr.ne', hT₀.ne']
  linear_combination (-2*T*Real.log T) * Real.sq_sqrt hx₀.le

/-- The numerical bound for the standard inclusive sharp sum. -/
theorem eventually_sharpZetaZeroSum_goldston_explicit_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ T : ℝ in atTop, ∀ {x : ℝ}, 3 ≤ x →
      ‖(Chebyshev.psi x : ℂ)-(x : ℂ)+sharpZetaZeroSum x T‖ <
        x/(2*T)+(4/3)*Real.sqrt x*Real.log T := by
  filter_upwards [eventually_goldston_truncation_explicit_of_rh hRH] with T hcut
  intro x hx
  rw [← sharpZeroSumOn_upTo]
  exact hcut _ hx (Finset.Subset.rfl) (fun z hz => le_of_lt (lt_of_not_ge (fun h => hz (mem_criticalStripZerosUpTo.mpr h))))

end AnalyticNumberTheory.PrimeDistribution

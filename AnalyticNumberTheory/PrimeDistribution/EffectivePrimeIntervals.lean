import AnalyticNumberTheory.PrimeDistribution.EffectiveGoldstonTruncation
import AnalyticNumberTheory.PrimeDistribution.ShortIntervalZeroSums
import AnalyticNumberTheory.PrimeDistribution.ConsecutivePrimeGaps

/-! # Numerical bounds for short intervals under the Riemann hypothesis

At height √x/log x, differencing two sharp formulas gives numerical bounds for the
Chebyshev increment on h ≤ x/5. Proper prime powers can then be removed to obtain
an explicit asymptotic constant for prime gaps.
-/

noncomputable section

open Complex Real Filter Finset Set Asymptotics
open scoped Classical Topology
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- The negative linear term in the Riemann–von Mangoldt formula makes the total
multiplicity strictly less than T log T / π for every sufficiently large T. -/
theorem eventually_symmetric_zero_count_lt_main :
    ∀ᶠ T : ℝ in atTop, (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z:ℝ)) < T*Real.log T/Real.pi := by
  obtain ⟨K,hK,H⟩ := riemannVonMangoldt_asymptotic
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (8*Real.pi),
    Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1/(4*Real.pi*K))] with T ht htπ hsmall
  have ht₀ : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  simp only [id_eq, Real.norm_of_nonneg hL, Real.norm_of_nonneg ht₀.le] at hsmall
  have herr : K*Real.log T ≤ T/(4*Real.pi) :=
    (mul_le_mul_of_nonneg_left hsmall hK.le).trans_eq (by field_simp)
  have hconstant : 7/8 < T/(4*Real.pi) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith [Real.pi_pos]
  have hlog : 1 ≤ Real.log (2*Real.pi*Real.exp 1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
  have hn := (abs_le.mp (H T ht)).2
  rw [Real.log_div ht₀.ne' (by positivity)] at hn
  have hd : T/(2*Real.pi) ≤ T/(2*Real.pi)*Real.log (2*Real.pi*Real.exp 1) :=
    le_mul_of_one_le_right (by positivity) hlog
  rw [sum_nontrivialZerosUpTo_multiplicity_eq_twice]
  have hid : 2*(T/(2*Real.pi)*Real.log T) = T*Real.log T/Real.pi := by ring
  have hhalf : 2*(T/(4*Real.pi))=T/(2*Real.pi) := by ring
  nlinarith only [hn,hd,herr,hconstant,hid,hhalf]

private theorem sqrt_div_log_tendsto : Tendsto (fun x : ℝ => Real.sqrt x/Real.log x) atTop atTop := by
  have hl : Real.log =o[atTop] Real.sqrt := by
    change Real.log =o[atTop] fun x : ℝ => Real.sqrt x
    simpa only [Real.sqrt_eq_rpow] using isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  refine tendsto_atTop.mpr fun M => ?_
  let C := max 1 M
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [hl.bound (inv_pos.mpr hc), eventually_gt_atTop (1:ℝ)] with x H hx
  have hxL := Real.log_pos hx
  rw [Real.norm_of_nonneg hxL.le, Real.norm_of_nonneg (Real.sqrt_nonneg x)] at H
  apply (le_max_right 1 M).trans
  rw [le_div_iff₀ hxL]
  exact (mul_le_mul_of_nonneg_left H hc.le).trans_eq (by field_simp)

/-- Differencing at height √x/log x gives an error below (5/2)√x log x uniformly
on 0 ≤ h ≤ x/5. The finite zero sum retains any choice of boundary ordinates. -/
theorem eventually_psi_interval_sub_zero_increment_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ x : ℝ in atTop, ∀ (S : Finset CriticalStripZeros) {h : ℝ}, 0 ≤ h → h ≤ x/5 →
      S ⊆ criticalStripZerosUpTo (Real.sqrt x/Real.log x) →
      (∀ z : CriticalStripZeros, z ∉ S → Real.sqrt x/Real.log x ≤ |(z:ℂ).im|) →
      ‖((Chebyshev.psi (x+h)-Chebyshev.psi x-h : ℝ):ℂ)+(sharpZeroSumOn (x+h) S-sharpZeroSumOn x S)‖ <
        (5/2)*Real.sqrt x*Real.log x := by
  filter_upwards [sqrt_div_log_tendsto.eventually (eventually_goldston_truncation_explicit_of_rh hRH),
    eventually_ge_atTop (3:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hcut hx hL
  intro S h hh hsmall hsub homit
  let T := Real.sqrt x/Real.log x
  let r := Real.sqrt x
  let M := r*Real.log x
  let E (v : ℝ) := (Chebyshev.psi v:ℂ)-(v:ℂ)+sharpZeroSumOn v S
  have hx₀ : 0 < x := by linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hx₀
  have hL₀ : 0 < Real.log x := by linarith
  have hT : 0 < T := div_pos hr hL₀
  have hxy : 3 ≤ x+h := by linarith
  have hlog : Real.log T ≤ Real.log x/2 :=
    (Real.log_le_log hT (div_le_self hr.le hL)).trans_eq (Real.log_sqrt hx₀.le)
  have hroot : Real.sqrt (x+h) ≤ 11/10*r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    dsimp only [r]
    nlinarith only [Real.sq_sqrt hx₀.le,hsmall,hx₀.le]
  have hquot : x/T = M := by
    dsimp only [T,M,r]
    field_simp [hr.ne',hL₀.ne']
    nlinarith only [Real.sq_sqrt hx₀.le]
  have hquot' : (x+h)/T ≤ (6/5)*M := by
    rw [← hquot, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  have hprod : Real.sqrt (x+h)*Real.log T ≤ (11/20)*M := by
    calc
      _ ≤ Real.sqrt (x+h)*(Real.log x/2) := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ ≤ (11/10*r)*(Real.log x/2) := mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = _ := by dsimp only [M]; ring
  have hprod' : r*Real.log T ≤ M/2 :=
    (mul_le_mul_of_nonneg_left hlog hr.le).trans_eq (by dsimp only [M]; ring)
  have h₁ : ‖E x‖ < (7/6)*M := by
    have H := hcut S hx hsub homit
    change ‖E x‖ < x/(2*T)+(4/3)*r*Real.log T at H
    rw [show x/(2*T)=x/T/2 by ring,hquot] at H
    linarith only [H,hprod']
  have h₂ : ‖E (x+h)‖ < (4/3)*M := by
    have H := hcut S hxy hsub homit
    change ‖E (x+h)‖ < (x+h)/(2*T)+(4/3)*Real.sqrt (x+h)*Real.log T at H
    rw [show (x+h)/(2*T)=(x+h)/T/2 by ring] at H
    linarith only [H,hquot',hprod]
  have he : ((Chebyshev.psi (x+h)-Chebyshev.psi x-h : ℝ):ℂ)+(sharpZeroSumOn (x+h) S-sharpZeroSumOn x S) =
      E (x+h)-E x := by dsimp only [E]; push_cast; ring
  rw [he]
  exact (norm_sub_le ..).trans_lt (by dsimp only [M,r] at h₁ h₂; linarith only [h₁,h₂])

/-- On RH each sharp residue changes by at most h/√x across [x,x+h]. -/
theorem norm_sharpZeroSumOn_increment_of_rh (hRH : RiemannHypothesisProp) (S : Finset CriticalStripZeros)
    {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ‖sharpZeroSumOn (x+h) S-sharpZeroSumOn x S‖ ≤ (h/Real.sqrt x)*(∑ z ∈ S, (zeroMultiplicity z:ℝ)) := by
  simp only [sharpZeroSumOn, ← sum_sub_distrib, ← mul_sub, mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun z _ => ?_
  obtain ⟨hz,h₀,h₁⟩ := mem_criticalStripZeros.mp z.property
  have hr := hRH z hz h₀ h₁
  have hb := short_interval_cpow_bound hx hh h₀ h₁
  rw [hr, show (1:ℝ)/2-1=-(1/2) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow] at hb
  rw [norm_mul, Complex.norm_natCast, mul_comm (h/Real.sqrt x)]
  exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using hb) (Nat.cast_nonneg _)

/-- The error in the short-interval prime-power mass is strictly less than
h/(2π)+(5/2)√x log x for every 0 ≤ h ≤ x/5 at sufficiently large x. -/
theorem eventually_psi_short_interval_explicit_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ x : ℝ in atTop, ∀ {h : ℝ}, 0 ≤ h → h ≤ x/5 →
      |Chebyshev.psi (x+h)-Chebyshev.psi x-h| < h/(2*Real.pi)+(5/2)*Real.sqrt x*Real.log x := by
  filter_upwards [eventually_psi_interval_sub_zero_increment_of_rh hRH,
    sqrt_div_log_tendsto.eventually eventually_symmetric_zero_count_lt_main,
    eventually_ge_atTop (3:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hE hN hx hL
  intro h hh hsmall
  let T := Real.sqrt x/Real.log x
  let S := criticalStripZerosUpTo T
  let J := sharpZeroSumOn (x+h) S-sharpZeroSumOn x S
  have hx₀ : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr hx₀
  have hL₀ : 0 < Real.log x := by linarith
  have hT : 0 < T := div_pos hr hL₀
  have hlog : Real.log T ≤ Real.log x/2 :=
    (Real.log_le_log hT (div_le_self hr.le hL)).trans_eq (Real.log_sqrt hx₀.le)
  have hsum : (∑ z ∈ S, (zeroMultiplicity z:ℝ)) < T*Real.log T/Real.pi := by
    apply lt_of_eq_of_lt ?_ hN
    apply Finset.sum_subtype_of_mem (s := nontrivialZerosUpTo T) (p := (· ∈ CriticalStripZeros))
      (fun z : ℂ => (zeroMultiplicity z:ℝ))
    intro z hz
    obtain ⟨ha,hb,hc,_⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_criticalStripZeros.mpr ⟨ha,hb,hc⟩
  have hJ : ‖J‖ ≤ h/(2*Real.pi) := by
    calc
      _ ≤ (h/Real.sqrt x)*(∑ z ∈ S, (zeroMultiplicity z:ℝ)) := norm_sharpZeroSumOn_increment_of_rh hRH S hx₀ hh
      _ ≤ (h/Real.sqrt x)*(T*(Real.log x/2)/Real.pi) := by gcongr; exact hsum.le.trans (by gcongr)
      _ = _ := by dsimp only [T]; field_simp
  have HE := hE S hh hsmall Finset.Subset.rfl (fun z hz =>
    le_of_lt (lt_of_not_ge (fun h => hz (mem_criticalStripZerosUpTo.mpr h))))
  let e := Chebyshev.psi (x+h)-Chebyshev.psi x-h
  change ‖(e:ℂ)+J‖ < _ at HE
  change |e| < _
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have he : (e:ℂ) = ((e:ℂ)+J)-J := by ring
  conv_lhs => rw [he]
  exact (norm_sub_le ..).trans_lt (by linarith only [HE,hJ])

/-- Every sufficiently large real x has a prime strictly above it within
3√x log x, under RH. The constant 3 is independent of the threshold. -/
theorem eventually_exists_prime_three_sqrt_log_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+3*Real.sqrt x*Real.log x := by
  let D := (Real.log 4+4)*3
  let δ := 1/2-3/(2*Real.pi)
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three]))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [eventually_psi_short_interval_explicit_of_rh hRH,
    sqrt_div_log_tendsto.eventually_ge_atTop 15, Real.tendsto_log_atTop.eventually_gt_atTop (2*D/δ),
    eventually_gt_atTop (1:ℝ)] with x hψ hratio hbig hx
  let r := Real.sqrt x
  let h := 3*r*Real.log x
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hr : 0 < r := Real.sqrt_pos.mpr hx₀
  have hrsq : r^2=x := Real.sq_sqrt hx₀.le
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hs : h ≤ x/5 := by
    have ht : 15*Real.log x ≤ r := (le_div_iff₀ hl).mp hratio
    dsimp only [h]
    nlinarith only [mul_le_mul_of_nonneg_left ht hr.le,hrsq]
  have hy : 0 < x+h := hx₀.trans_le (le_add_of_nonneg_right hh)
  have hroot : Real.sqrt (x+h) ≤ 2*r := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hrsq,hs,hx₀.le]⟩
  have hpow : Chebyshev.psi (x+h)-Chebyshev.theta (x+h) ≤ D*(2*r) :=
    (le_abs_self _).trans ((abs_psi_sub_theta_le_mul_sqrt (x+h)).trans (mul_le_mul_of_nonneg_left hroot hD))
  have hψ' := (abs_lt.mp (hψ hh hs)).1
  have hgap : 2*D*r < δ*(r*Real.log x) := (mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hbig) hr).trans_eq (by ring)
  have hcoef : h-h/(2*Real.pi)-(5/2)*r*Real.log x = δ*(r*Real.log x) := by dsimp only [h,δ]; ring
  apply Chebyshev.exists_prime_of_theta_lt
  change Chebyshev.theta x < Chebyshev.theta (x+h)
  linarith only [hψ',hpow,hgap,hcoef,Chebyshev.theta_le_psi x]

/-- At all sufficiently large indices, the gap after p is at most 3√p log p on RH. -/
theorem eventually_consecutivePrimeGap_three_sqrt_log_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ n : ℕ in atTop, consecutivePrimeGap n ≤
      3*Real.sqrt (Nat.nth Nat.Prime n : ℝ)*Real.log (Nat.nth Nat.Prime n : ℝ) :=
  consecutivePrimeGap_le_of_interval (h := fun x => 3*Real.sqrt x*Real.log x)
    (eventually_exists_prime_three_sqrt_log_of_rh hRH)

end AnalyticNumberTheory.PrimeDistribution

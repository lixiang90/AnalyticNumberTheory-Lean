import AnalyticNumberTheory.AnalyticTools.GeometricRescaling
import AnalyticNumberTheory.SieveMethods.BinarySieveProduct
import AnalyticNumberTheory.SieveMethods.BrunGeometricSupport

/-! # Uniform geometric windows in a sieve of dimension two -/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace AnalyticNumberTheory.SieveMethods

/-- For geometric cutoffs wᵢ = exp(qⁱ⁺¹ log z), the quotient P(wᵢ/2)/P(z)
is at most exp(2u(i+1)), simultaneously in every layer for all large z,
provided exp(−u) < q. Using wᵢ/2 includes primes equal to the cutoff. -/
theorem eventually_binarySieveProduct_windows {q u : ℝ} (hq : 0 < q) (hqu : Real.exp (-u) < q) :
    ∀ᶠ z : ℝ in atTop, ∀ i : ℕ,
      binarySieveProduct (brunGeometricCutoff z q i/2)/binarySieveProduct z ≤
        Real.exp (2*u*((i+1 : ℕ) : ℝ)) := by
  let c := (Real.exp (-Real.eulerMascheroniConstant))^2*(2*twinPrimeEulerConstant)
  let A (t : ℝ) := t^2 * binarySieveProduct (Real.exp t)
  let B (t : ℝ) := t^2 * binarySieveProduct (Real.exp t/2)
  have hc : 0 < c := by dsimp [c]; have := twinPrimeEulerConstant_pos; positivity
  have hA : Tendsto A atTop (𝓝 c) := by
    simpa only [A,Function.comp_def,Real.log_exp] using tendsto_log_sq_mul_binarySieveProduct.comp Real.tendsto_exp_atTop
  have hshift : Tendsto (fun t : ℝ => t-Real.log 2) atTop atTop :=
    by simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-Real.log 2) tendsto_id
  have hratio : Tendsto (fun t : ℝ => 1+Real.log 2/(t-Real.log 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hshift :
      Tendsto (fun t : ℝ => Real.log 2/(t-Real.log 2)) atTop (𝓝 0))
  have hB : Tendsto B atTop (𝓝 c) := by
    have h := (hratio.pow 2).mul (hA.comp hshift)
    simp only [one_pow,one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (Real.log 2)] with t ht
    change (1+Real.log 2/(t-Real.log 2))^2 *((t-Real.log 2)^2*binarySieveProduct (Real.exp (t-Real.log 2))) = _
    rw [Real.exp_sub,Real.exp_log (by norm_num : 0 < (2:ℝ))]
    dsimp only [B]
    field_simp [ne_of_gt (sub_pos.mpr ht)]
    ring
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hB.eventually_lt_const (by linarith : c<c+1))
  have hBdd (t : ℝ) (ht : 0 ≤ t) : B t ≤ max (c+1) ((max K 0)^2) := by
    by_cases h : K ≤ t
    · exact (hK t h).le.trans (le_max_left ..)
    · apply le_trans _ (le_max_right ..)
      apply (mul_le_of_le_one_right (sq_nonneg t) (binarySieveProduct_le_one _)).trans
      exact pow_le_pow_left₀ ht ((le_of_not_ge h).trans (le_max_left ..)) 2
  have hbase : 1 < q^2 * Real.exp (2*u) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos u)] at hqu
    calc
      (1:ℝ) = 1^2 := by norm_num
      _ < (q*Real.exp u)^2 := by gcongr
      _ = _ := by rw [show 2*u=u+u by ring,Real.exp_add]; ring
  have hwin := AnalyticTools.eventually_geometric_rescalings_le hA hB hc hq hbase hBdd
  filter_upwards [Real.tendsto_log_atTop.eventually hwin,eventually_gt_atTop (1:ℝ)] with z hz hz₁
  intro i
  let n := i+1
  have hw := hz n (by dsimp [n]; omega)
  change (Real.log z*q^n)^2 * binarySieveProduct (Real.exp (Real.log z*q^n)/2) ≤
    ((Real.log z)^2 * binarySieveProduct (Real.exp (Real.log z))) * (q^2*Real.exp (2*u))^n at hw
  rw [Real.exp_log (by linarith)] at hw
  have hlog := Real.log_pos hz₁
  have hmul : 0 < (Real.log z)^2 * (q^n)^2 := by positivity
  rw [div_le_iff₀ (binarySieveProduct_pos z)]
  change binarySieveProduct (Real.exp (Real.log z*q^n)/2) ≤ Real.exp (2*u*(n:ℝ))*binarySieveProduct z
  rw [mul_comm (2*u) (n:ℝ),Real.exp_nat_mul]
  apply le_of_mul_le_mul_left _ hmul
  calc
    _ = (Real.log z*q^n)^2 * binarySieveProduct (Real.exp (Real.log z*q^n)/2) := by ring
    _ ≤ _ := hw
    _ = _ := by rw [mul_pow,show (q^2)^n = (q^n)^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm]]; ring

end AnalyticNumberTheory.SieveMethods

import AnalyticNumberTheory.SieveMethods.IntervalSieve
import AnalyticNumberTheory.SieveMethods.PureBrunAsymptotic

/-! # Rough numbers in translating intervals -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace AnalyticNumberTheory.SieveMethods

/-- If the length and the cutoff grow with log z ≤ a log u/log log u,
and 2a exp(1+2a) < 1, the number of integers in (x,x+u] with no prime
divisor at most z is asymptotic to exp(−γ) u/log z. The translate x
is arbitrary, subject only to eventual nonnegativity. -/
theorem tendsto_rough_interval {ι : Type*} {l : Filter ι} {x u z : ι → ℝ}
    {a : ℝ} (ha : 0 < a) (hQ : 2*a*exp (1+2*a) < 1)
    (hx : ∀ᶠ i in l, 0 ≤ x i) (hu : Tendsto u l atTop) (hz : Tendsto z l atTop)
    (hcut : ∀ᶠ i in l, log (z i) ≤ a*log (u i)/log (log (u i))) :
    Tendsto (fun i => (siftedCountOf (Ioc ⌊x i⌋₊ ⌊x i + u i⌋₊) (primeProd (z i)):ℝ) *
      log (z i) / u i) l (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨b,hb,hbQ⟩ : ∃ b : ℝ, 2*a < b ∧ b*exp (1+b) < 1 := by
    have h : Continuous (fun b : ℝ => b*exp (1+b)) := by fun_prop
    have H := (h.continuousAt (x := 2*a)).eventually (gt_mem_nhds hQ)
    exact (eventually_mem_nhdsWithin.and (H.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ b in 𝓝[>] (2*a), 2*a < b ∧ b*exp (1+b) < 1).exists
  have hb₀ : 0 < b := by linarith
  have hb' : a*(1*2/b) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ hb₀]
    linarith
  let s := fun i => intervalSieveData (x i) (u i)
  have hs : ∀ᶠ i in l, (s i).pureBrunBounds (z i) 1 2 := by
    filter_upwards [hx, hu.eventually (eventually_ge_atTop 0)] with i hi hui
    exact intervalSieveData_pureBrunBounds hi hui _
  have hratio := tendsto_pure_brun_ratio (s := s) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 2) hb₀ ha hbQ hb' hu hz hs hcut
  have h := hratio.mul (PrimeDistribution.mertens_third_theorem_tendsto.comp hz)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with i
  have hV := (s i).eulerProd_pos (z i)
  change (siftedCountOf (Ioc ⌊x i⌋₊ ⌊x i + u i⌋₊) (primeProd (z i)):ℝ) /
    (u i*(s i).eulerProd (z i)) *
    (log (z i) * ∏ p ∈ primeFinset (z i), (1 - (p:ℝ)⁻¹)) = _
  rw [← intervalSieveData_eulerProd (x i) (u i)]
  change _ / (_ * (s i).eulerProd (z i)) * (_ * (s i).eulerProd (z i)) = _
  rw [div_mul_eq_div_div,← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hV.ne',
    div_mul_eq_mul_div]

/-- A concrete admissible range for the rough-number asymptotic:
log z ≤ log u / (8 log log u). -/
theorem tendsto_rough_interval_eighth {ι : Type*} {l : Filter ι} {x u z : ι → ℝ}
    (hx : ∀ᶠ i in l, 0 ≤ x i) (hu : Tendsto u l atTop) (hz : Tendsto z l atTop)
    (hcut : ∀ᶠ i in l, log (z i) ≤ log (u i)/(8 * log (log (u i)))) :
    Tendsto (fun i => (siftedCountOf (Ioc ⌊x i⌋₊ ⌊x i + u i⌋₊) (primeProd (z i)):ℝ) *
      log (z i) / u i) l (𝓝 (exp (-eulerMascheroniConstant))) := by
  apply tendsto_rough_interval (by norm_num : (0:ℝ) < 1/8) _ hx hu hz
  · filter_upwards [hcut] with i hi
    convert hi using 1
    ring
  · have h : exp (1+2*(1/8)) < 4 := by
      rw [← lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 4),show (4:ℝ) = 2*2 by norm_num,
        log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    linarith

end AnalyticNumberTheory.SieveMethods

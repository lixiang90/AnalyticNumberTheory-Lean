import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Inverting a square-root conductor estimate with logarithmic losses -/

noncomputable section

namespace AnalyticNumberTheory.AnalyticTools

/-- A gap bounded below by 1/(C√f logᵏ(f+2)) and above by A/log X forces
f to grow at least as (log X)²/(log log X)²ᵏ, with explicit constants. -/
theorem conductor_lower_bound_of_logarithmic_gap (k : ℕ) {f C A X β : ℝ}
    (hf : 0 < f) (hC : 0 < C) (hA : 0 < A) (hX : 3 ≤ Real.log X)
    (hgap : 1/(C*Real.sqrt f*(Real.log (f+2))^k) ≤ 1-β) (hnear : 1-A/Real.log X ≤ β) :
    (Real.log X)^2/((max 1 (3^k*C*A))^2*(Real.log (Real.log X))^(2*k)) ≤ f := by
  let L := Real.log X
  let l := Real.log L
  let K := max 1 (3^k*C*A)
  have hfl : 0 < Real.log (f+2) := Real.log_pos (by linarith)
  have hK : 1 ≤ K := le_max_left ..
  have hKp : 0 < K := zero_lt_one.trans_le hK
  change 3 ≤ L at hX
  have hL : 0 < L := by linarith only [hX]
  have hl : 1 ≤ l := (Real.le_log_iff_exp_le hL).mpr (by linarith [Real.exp_one_lt_d9])
  have hlp : 0 < l := zero_lt_one.trans_le hl
  change L^2/(K^2*l^(2*k)) ≤ f
  apply (div_le_iff₀ (by positivity)).mpr
  by_cases hsize : L^2 ≤ f
  · exact hsize.trans (le_mul_of_one_le_right hf.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hl)))
  · have hlog : Real.log (f+2) ≤ 3*l := by
      have hc : f+2 ≤ L^3 := by
        nlinarith only [le_of_not_ge hsize,hX,sq_nonneg L,mul_nonneg (sq_nonneg L) (by linarith : 0≤L-2)]
      simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0<f+2) hc
    change 1-A/L ≤ β at hnear
    have hg : L ≤ A*(C*Real.sqrt f*(Real.log (f+2))^k) := by
      have h := (div_le_div_iff₀ (by positivity : 0<C*Real.sqrt f*(Real.log (f+2))^k) hL).mp
        (hgap.trans (by linarith only [hnear] : 1-β ≤ A/L))
      linarith only [h]
    have hroot : L ≤ K*Real.sqrt f*l^k := by
      calc
        _ ≤ A*(C*Real.sqrt f*(Real.log (f+2))^k) := hg
        _ ≤ A*(C*Real.sqrt f*(3*l)^k) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfl.le hlog k) (by positivity)) hA.le
        _ = (3^k*C*A)*(Real.sqrt f*l^k) := by rw [mul_pow]; ring
        _ ≤ K*(Real.sqrt f*l^k) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
        _ = _ := by ring
    apply (pow_le_pow_left₀ hL.le hroot 2).trans_eq
    rw [mul_pow,mul_pow,Real.sq_sqrt hf.le,← pow_mul,Nat.mul_comm k 2]
    ring

end AnalyticNumberTheory.AnalyticTools

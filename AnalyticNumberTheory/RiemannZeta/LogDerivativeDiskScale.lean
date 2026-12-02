import AnalyticNumberTheory.PrimeDistribution.VinogradovKorobovWidth

/-! # A disk scale inside the Vinogradov–Korobov region -/

noncomputable section

open Real Filter
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.RiemannZeta

/-- Horizontal scale at which a logarithmic disk bound of size O(log log T)
produces an O(log T / log log T) logarithmic-derivative estimate. -/
def logDerivativeDiskScale (T : ℝ) : ℝ := (Real.log (Real.log T))^2 / Real.log T

/-- At height T the disk fits the zero-free width throughout the adjacent
height range, and the Vinogradov–Korobov growth exponent on it is bounded. -/
theorem eventually_logDerivativeDiskScale {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, let L := Real.log T; let l := Real.log L; let h := logDerivativeDiskScale T
      32 ≤ T ∧ 4 ≤ L ∧ 1 ≤ l ∧ 0 < h ∧ h ≤ 1/4 ∧ h^(3/2:ℝ)*L ≤ 1 ∧
      ∀ v : ℝ, T/2 ≤ v → v ≤ 2*T → 0 < vinogradovKorobovDenom v ∧ h * vinogradovKorobovDenom v ≤ b := by
  let ε := min 1 (b/2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos hb)
  have hsmall := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (7/3:ℝ) (by norm_num : (0:ℝ)<1/3)).bound hε)
  have hquarter := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1/4))
  filter_upwards [eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,hsmall,hquarter]
    with T hT hL₄ hl₁ hrate hq
  let L := Real.log T
  let l := Real.log L
  let h := logDerivativeDiskScale T
  change 4 ≤ L at hL₄
  change 1 ≤ l at hl₁
  have hL : 0 < L := by linarith
  have hl : 0 < l := by linarith
  change ‖l^(7/3:ℝ)‖ ≤ ε*‖L^(1/3:ℝ)‖ at hrate
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hrate
  change ‖l^(2:ℝ)‖ ≤ (1/4)*‖L^(1:ℝ)‖ at hq
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hL.le] at hq
  have hh : 0 < h := div_pos (pow_pos hl 2) hL
  have hbase : l^2 ≤ L^(1/3:ℝ) := by
    calc l^2 = l^(2:ℝ) := (Real.rpow_two _).symm
         _ ≤ l^(7/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)
         _ ≤ ε*L^(1/3:ℝ) := hrate
         _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hL.le _) (min_le_left ..)
  have hscale : h ≤ L^(-(2/3):ℝ) := by
    change l^2/L ≤ _
    rw [div_le_iff₀ hL,←Real.rpow_add_one hL.ne']
    norm_num
    exact hbase
  have hg : h^(3/2:ℝ)*L ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hh.le hscale (by norm_num : (0:ℝ)≤3/2)) hL.le).trans_eq
    rw [←Real.rpow_mul hL.le,←Real.rpow_add_one hL.ne']
    norm_num
  refine ⟨hT,hL₄,hl₁,hh,(div_le_iff₀ hL).mpr hq,hg,?_⟩
  intro v hv₁ hv₂
  have hv₀ : 0 < v := by linarith
  have hvL : 1 < Real.log v := (Real.lt_log_iff_exp_lt hv₀).mpr (by linarith [Real.exp_one_lt_d9])
  have hvLL := Real.log_pos hvL
  have hvlog := Real.log_le_log hv₀ (show v ≤ T^2 by nlinarith)
  rw [Real.log_pow] at hvlog
  change Real.log v ≤ 2*L at hvlog
  have hvlog' := Real.log_le_log (by linarith : 0 < Real.log v) hvlog
  rw [Real.log_mul (by norm_num) hL.ne'] at hvlog'
  have hvll : Real.log (Real.log v) ≤ 2*l := by
    change _ ≤ Real.log 2 + l at hvlog'
    linarith only [hvlog',hl₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hD : vinogradovKorobovDenom v ≤ 2*(L^(2/3:ℝ)*l^(1/3:ℝ)) := by
    calc
      _ ≤ (2*L)^(2/3:ℝ)*(2*l)^(1/3:ℝ) := mul_le_mul
        (Real.rpow_le_rpow (by linarith) hvlog (by norm_num))
        (Real.rpow_le_rpow hvLL.le hvll (by norm_num)) (Real.rpow_nonneg hvLL.le _) (by positivity)
      _ = ((2:ℝ)^(2/3:ℝ)*2^(1/3:ℝ))*(L^(2/3:ℝ)*l^(1/3:ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hL.le,Real.mul_rpow (by norm_num) hl.le]; ring
      _ = _ := by rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]; norm_num
  have hprod : L^(2/3:ℝ)*L^(1/3:ℝ)=L := by rw [←Real.rpow_add hL]; norm_num
  have hpow : l^2*l^(1/3:ℝ)=l^(7/3:ℝ) := by rw [←Real.rpow_two,←Real.rpow_add hl]; norm_num
  refine ⟨mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hvLL _),?_⟩
  change (l^2/L)*vinogradovKorobovDenom v ≤ b
  rw [div_mul_eq_mul_div,div_le_iff₀ hL]
  calc
    l^2*vinogradovKorobovDenom v ≤ l^2*(2*(L^(2/3:ℝ)*l^(1/3:ℝ))) :=
      mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    _ = 2*L^(2/3:ℝ)*l^(7/3:ℝ) := by rw [←hpow]; ring
    _ ≤ 2*L^(2/3:ℝ)*(ε*L^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = (2*ε)*(L^(2/3:ℝ)*L^(1/3:ℝ)) := by ring
    _ = 2*ε*L := by rw [hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [show ε≤b/2 from min_le_right ..]) hL.le

end AnalyticNumberTheory.RiemannZeta

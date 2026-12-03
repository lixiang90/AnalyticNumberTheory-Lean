import AnalyticNumberTheory.PrimeDistribution.CharacterPerronEdgeBounds
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronHeights

/-! # Vanishing of the three auxiliary character Perron integrals -/

noncomputable section

open Complex Filter
open scoped Topology
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- For each primitive character and x>1 there is a good ordinate in every integer
unit interval. With the left edge at −2n−1/2, the upper, lower and left integrals
all tend to zero. -/
theorem exists_tendsto_characterPerron_edges {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x : ℝ} (hx : 1 < x) :
    ∃ t : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) ∧
      (∀ n : ℕ, ∀ z ∈ criticalStripZeroFinset χ (-(t n)) (t n), |z.im| ≠ t n) ∧
      Tendsto (fun n => characterPerronHorizontal χ x n (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => characterPerronHorizontal χ x n (-(t n))) atTop (𝓝 0) ∧
      Tendsto (fun n => characterPerronLeftIntegral χ x n (t n)) atTop (𝓝 0) := by
  obtain ⟨t,C,hC,ht,hoff,H⟩ := exists_characterPerron_rectangle_heights hp hq
  have hlog := Real.log_pos hx
  have hx₀ := zero_lt_one.trans hx
  let D := x^2/Real.log x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hrate : Tendsto (fun n : ℕ => (Real.log n)^2/(n : ℝ)) atTop (𝓝 0) := by
    have he : Tendsto (fun u : ℝ => (Real.log u)^2/u) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    exact he.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpos : ∀ n : ℕ, 0 ≤ t n := fun n => (Nat.cast_nonneg n).trans (ht n).1
  have hhor (y : ℕ → ℝ) (hy : ∀ n, |y n|=t n) :
      Tendsto (fun n => characterPerronHorizontal χ x n (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa using hrate.const_mul (C*D))
    filter_upwards [H,eventually_ge_atTop 1] with n hbounds hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0:ℝ) < n := by linarith
    have hy₀ : 0 < |y n| := (hn₀.trans_le (ht n).1).trans_eq (hy n).symm
    have h := norm_characterPerronHorizontal_le (χ:=χ) hx hy₀ (by positivity : 0 ≤ C*(Real.log n)^2) n
      (fun σ hs => hbounds.1 σ hs (y n) (hy n))
    rw [hy n] at h
    apply h.trans
    change C*(Real.log n)^2/t n*D ≤ _
    calc _ ≤ C*(Real.log n)^2/n*D := mul_le_mul_of_nonneg_right
           (div_le_div_of_nonneg_left (by positivity) hn₀ (ht n).1) hD
         _ = _ := by ring
  refine ⟨t,ht,hoff,hhor t (fun n => abs_of_nonneg (hpos n)),hhor (fun n => -(t n))
    (fun n => by rw [abs_neg,abs_of_nonneg (hpos n)]),?_⟩
  have hlrate := tendsto_pow_const_div_const_pow_of_one_lt 2 hx
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using hlrate.const_mul (4*C))
  filter_upwards [H,eventually_ge_atTop 1] with n hbounds hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hlogn := Real.log_nonneg hn'
  have ht₂ : t n ≤ 2*n := by linarith [(ht n).2]
  have hln : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn₀]
  apply (norm_characterPerronLeftIntegral_le hx.le (hpos n) (by positivity) hn hbounds.2).trans
  calc _ ≤ 2*(2*n)*(C*(n:ℝ))*(x^n)⁻¹ := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           exact mul_le_mul (mul_le_mul_of_nonneg_left ht₂ (by norm_num))
             (mul_le_mul_of_nonneg_left hln hC.le) (by positivity) (by positivity)
       _ = _ := by ring

end AnalyticNumberTheory.PrimeDistribution

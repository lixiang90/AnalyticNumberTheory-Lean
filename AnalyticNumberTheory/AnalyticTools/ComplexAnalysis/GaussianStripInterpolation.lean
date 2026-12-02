import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof

/-! # Height-localized interpolation on a vertical strip

A Gaussian centered at the evaluation point absorbs changes of the height on the boundary.
This keeps the interpolation constant independent of the conductor and of the constants in
the interior polynomial growth condition.
-/

noncomputable section

open Complex Real Set

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Interpolate a conductor-height power on the left edge against a constant on the right.
The numerical factor depends only on the width of the strip for every exponent in [0,1]. -/
theorem norm_le_conductor_height_interpolation {a b Q D α : ℝ} (hab : a < b) (hQ : 1 ≤ Q)
    (hD : 0 ≤ D) (hα : α ∈ Icc (0:ℝ) 1) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (verticalStripOpen a b))
    (hg : ∃ A γ : ℝ, 0 ≤ A ∧ ∀ z ∈ verticalStripOpen a b, ‖f z‖ ≤ A*(|z.im|+2)^γ)
    (hl : ∀ v : ℝ, ‖f ((a:ℂ)+(v:ℂ)*I)‖ ≤ D*(Q*(|v|+2))^α)
    (hr : ∀ v : ℝ, ‖f ((b:ℂ)+(v:ℂ)*I)‖ ≤ D) {s : ℂ} (hs : s.re ∈ Icc a b) :
    ‖f s‖ ≤ 2*Real.exp ((b-a)^2)*D*(Q*(|s.im|+2))^(α*((b-s.re)/(b-a))) := by
  obtain ⟨A,γ,hA,HA⟩ := hg
  let Y := Q*(|s.im|+2)
  let m := α/(b-a)
  let E := Real.exp ((b-a)^2)
  have hE : 0 < E := Real.exp_pos _
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg s.im])
  have hY0 := zero_lt_one.trans_le hY
  have hm : 0 ≤ m := div_nonneg hα.1 (sub_pos.mpr hab).le
  let W (z : ℂ) := Complex.exp ((z-s)^2) * (Y:ℂ)^((z-(b:ℂ))*(m:ℂ))
  have hdW : Differentiable ℂ W := by
    refine Differentiable.mul (by fun_prop) (Differentiable.const_cpow (by fun_prop) (.inl ?_))
    exact_mod_cast hY0.ne'
  have hwn (z : ℂ) : ‖W z‖ = Real.exp ((z.re-s.re)^2-(z.im-s.im)^2)*Y^((z.re-b)*m) := by
    dsimp only [W]
    rw [norm_mul,Complex.norm_exp,Complex.norm_cpow_eq_rpow_re_of_pos hY0]
    simp [pow_two,Complex.mul_re]
  have hsquare {r : ℝ} (h : r ∈ Icc a b) : (r-s.re)^2 ≤ (b-a)^2 := by
    nlinarith only [mul_nonneg (show 0≤b-a-(r-s.re) by linarith [h.2,hs.1])
      (show 0≤b-a+(r-s.re) by linarith [h.1,hs.2])]
  have hW {z : ℂ} (hz : z.re ∈ Icc a b) : ‖W z‖ ≤ E := by
    rw [hwn]
    have hw := Real.rpow_le_one_of_one_le_of_nonpos hY (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2) hm)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hw).trans (Real.exp_le_exp.mpr (by linarith [hsquare hz,sq_nonneg (z.im-s.im)]))
  let F := f*W
  have hF : DiffContOnCl ℂ F (verticalStripOpen a b) :=
    ⟨hf.1.mul hdW.differentiableOn,hf.2.mul hdW.continuous.continuousOn⟩
  have hFbound (z : ℂ) (hz : z ∈ verticalStripOpen a b) :
      ‖F z‖ ≤ (A*E)*Real.exp (|γ| *(|z.im|+2)^(1:ℝ)) := by
    change ‖f z*W z‖ ≤ _
    rw [norm_mul,Real.rpow_one]
    have hx : 1 ≤ |z.im|+2 := by linarith [abs_nonneg z.im]
    have hpow : (|z.im|+2)^γ ≤ Real.exp (|γ| *(|z.im|+2)) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx)]
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact mul_le_mul (le_abs_self _) (Real.log_le_self (by positivity)) (Real.log_nonneg hx) (abs_nonneg _)
    calc ‖f z‖*‖W z‖ ≤ (A*(|z.im|+2)^γ)*E :=
          mul_le_mul (HA z hz) (hW ⟨hz.1.le,hz.2.le⟩) (norm_nonneg _) (by positivity)
         _ ≤ _ := by rw [mul_right_comm A]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hE.le)
  let C := 2*E*D
  have hright (v : ℝ) : ‖F ((b:ℂ)+(v:ℂ)*I)‖ ≤ C := by
    change ‖f _*W _‖ ≤ _
    rw [norm_mul]
    have he := mul_le_mul (hr v) (hW (z := (b:ℂ)+(v:ℂ)*I) (by simpa using right_mem_Icc.mpr hab.le)) (norm_nonneg _) hD
    apply he.trans
    dsimp [C]; nlinarith only [mul_nonneg hE.le hD]
  have hleft (v : ℝ) : ‖F ((a:ℂ)+(v:ℂ)*I)‖ ≤ C := by
    let r := v-s.im
    have ht : |v| ≤ |s.im|+|r| := by simpa [r] using abs_add_le s.im (v-s.im)
    have hbase : Q*(|v|+2) ≤ Y*(1+|r|) := by
      dsimp [Y]; rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hQ)
      nlinarith only [ht,abs_nonneg r,mul_nonneg (abs_nonneg s.im) (abs_nonneg r)]
    have hp := Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hQ) (by positivity)) hbase hα.1
    rw [Real.mul_rpow hY0.le (by positivity)] at hp
    have hp' : (Q*(|v|+2))^α ≤ Y^α*(1+|r|) := hp.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg r] : 1≤1+|r|) hα.2).trans_eq (Real.rpow_one _))
      (Real.rpow_nonneg hY0.le _))
    have hgauss : (1+|r|)*Real.exp ((a-s.re)^2-r^2) ≤ 2*E := by
      rw [Real.exp_sub,mul_div_assoc',div_le_iff₀ (Real.exp_pos _)]
      have he : 1+|r| ≤ 2*Real.exp (r^2) := by
        nlinarith only [Real.add_one_le_exp (r^2),sq_nonneg (|r|-1),sq_abs r,sq_nonneg r]
      have hsq := Real.exp_le_exp.mpr (hsquare (left_mem_Icc.mpr hab.le))
      calc _ ≤ (2*Real.exp (r^2))*E := mul_le_mul he hsq (Real.exp_pos _).le (by positivity)
           _ = _ := by ring
    have hpow : (a-b)*m = -α := by dsimp [m]; field_simp [(sub_pos.mpr hab).ne']; ring
    change ‖f _*W _‖ ≤ _
    rw [norm_mul,hwn]
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,add_zero,zero_add,hpow]
    change ‖f _‖*(Real.exp ((a-s.re)^2-r^2)*Y^(-α)) ≤ C
    have he := mul_le_mul_of_nonneg_right ((hl v).trans (mul_le_mul_of_nonneg_left hp' hD))
      (mul_nonneg (Real.exp_pos ((a-s.re)^2-r^2)).le (Real.rpow_nonneg hY0.le (-α)))
    apply he.trans
    rw [Real.rpow_neg hY0.le]
    calc D*(Y^α*(1+|r|))*(Real.exp ((a-s.re)^2-r^2)*(Y^α)⁻¹)
            = D*((1+|r|)*Real.exp ((a-s.re)^2-r^2)) := by
                field_simp [(Real.rpow_pos_of_pos hY0 α).ne']
         _ ≤ D*(2*E) := mul_le_mul_of_nonneg_left hgauss hD
         _ = C := by dsimp [C]; ring
  have H := phragmen_lindelof_vertical_strip_of_exp_rpow_le hab hF (mul_nonneg hA hE.le) hFbound hleft hright (z := s) hs
  change ‖f s*W s‖ ≤ C at H
  rw [norm_mul,hwn] at H
  simp only [sub_self,zero_pow (by decide : 2≠0),Real.exp_zero,one_mul] at H
  have hm' : (s.re-b)*m = -(α*((b-s.re)/(b-a))) := by dsimp [m]; ring
  rw [hm',Real.rpow_neg hY0.le,← div_eq_mul_inv] at H
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hY0 _)).mp H

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

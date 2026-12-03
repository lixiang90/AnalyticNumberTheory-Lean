import AnalyticNumberTheory.PrimeDistribution.PageWindowExceptionalPower
import AnalyticNumberTheory.PrimeDistribution.PageProgressionMainEstimate
import AnalyticNumberTheory.PrimeDistribution.LargeModulusChebyshev

/-! # Uniform prime-distribution estimates for a prescribed range of moduli -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- The two errors from zero ordinates and from the real-zero gap at the
prescribed modulus cutoff Q. -/
def pageWindowError (c x Q : ℝ) : ℝ :=
  x*Real.exp (-c*Real.sqrt (Real.log x))+x*Real.exp (-c*(Real.log x/Real.log Q))

/-- The Page window error absorbs absolute constants down to x = 2. -/
theorem one_le_pageWindowError {c x : ℝ} (hc : c ≤ 1/4) (hx : 2 ≤ x) (Q : ℝ) :
    1 ≤ pageWindowError c x Q :=
  (one_le_page_error_scale hc hx).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.exp_pos _).le))

/-- For each Q ≥ 3 choose one possible exceptional conductor, independently
of x. For every x ≥ Q the same two exponential errors control ψ and θ in
every reduced class of every nonexcluded modulus up to Q. -/
theorem page_window_psiAP_thetaAP :
    ∃ b c C : ℝ, 0 < b ∧ b ≤ 1/4 ∧ 0 < c ∧ c ≤ 1/4 ∧ 0 < C ∧
      ∀ {Q : ℝ}, 3 ≤ Q → ∃ d : ℕ,
        (d=0 ∨ ∃ χ : DirichletCharacter ℂ d, PageExceptionalCharacter Q b χ) ∧
        ∀ {x : ℝ}, Q ≤ x → ∀ {q a : ℕ} [NeZero q], (q : ℝ) ≤ Q → ¬d ∣ q → a.Coprime q →
          ∀ {y : ℝ}, 1 ≤ y → y ≤ x →
            |psiAP y q a-y/q.totient| ≤ C*pageWindowError c x Q ∧
            |thetaAP y q a-y/q.totient| ≤ C*pageWindowError c x Q := by
  obtain ⟨b,hb,hb',HW⟩ := exists_page_real_zero_window
  obtain ⟨κ,s,A,hκ,hκ',hs,hs',hA,HP⟩ := page_psiAP_thetaAP_exceptional
  obtain ⟨B,hB,HB⟩ := large_modulus_psiAP_thetaAP hκ
  let c := min s (b/3)
  let C := max A (max 2 B)
  have hc : 0 < c := lt_min hs (by positivity)
  have hc₁ : c ≤ s := min_le_left ..
  have hc₂ : c ≤ b/3 := min_le_right ..
  have hcκ := hc₁.trans hs'
  have hC : 0 < C := hA.trans_le (le_max_left ..)
  have hCA : A ≤ C := le_max_left ..
  have hC₂ : 2 ≤ C := (le_max_left 2 B).trans (le_max_right ..)
  have hCB : B ≤ C := (le_max_right 2 B).trans (le_max_right ..)
  refine ⟨b,c,C,hb,hb',hc,by linarith,hC,?_⟩
  intro Q hQ
  obtain ⟨d,hd,HD⟩ := HW hQ
  refine ⟨d,hd,?_⟩
  intro x hQx q a _ hq hnd ha y hy hyx
  have hx : 2 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).mpr (by linarith [Real.exp_one_lt_three])
  let u := Real.sqrt (Real.log x)
  let v := Real.log x/Real.log Q
  let E₁ := x*Real.exp (-c*u)
  let E₂ := x*Real.exp (-c*v)
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := div_nonneg (zero_le_one.trans hL) (Real.log_nonneg (by linarith))
  have relax {k z : ℝ} (hk : c ≤ k) (hz : 0 ≤ z) :
      x*Real.exp (-k*z) ≤ x*Real.exp (-c*z) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hk hz])) hx₀.le
  change _ ≤ C*(E₁+E₂) ∧ _ ≤ C*(E₁+E₂)
  by_cases hsmall : (q : ℝ) ≤ Real.exp (κ*u)
  · obtain ⟨_,HE⟩ := HP hx
    obtain ⟨Z,_,HZ⟩ := HE hsmall
    obtain ⟨hψ,hθ⟩ := HZ ha hy hyx
    have hsE : A*x*Real.exp (-s*u) ≤ C*E₁ := by
      rw [mul_assoc]
      exact mul_le_mul hCA (relax hc₁ hu) (by positivity) hC.le
    have hp := abs_progressionPowerMain_sub_linear_le_window HD hq hnd Z a hy hyx
    have hpE : |progressionPowerMain Z a y-y/q.totient| ≤ C*E₂ :=
      hp.trans (mul_le_mul hC₂ (relax hc₂ hv) (by positivity) hC.le)
    have transfer {t : ℝ} (ht : |t-progressionPowerMain Z a y| ≤ A*x*Real.exp (-s*u)) :
        |t-y/q.totient| ≤ C*(E₁+E₂) :=
      (abs_sub_le t (progressionPowerMain Z a y) (y/q.totient)).trans
        ((add_le_add (ht.trans hsE) hpE).trans_eq (mul_add ..).symm)
    exact ⟨transfer hψ,transfer hθ⟩
  · obtain ⟨hψ,hθ⟩ := HB (q:=q) (a:=a) hL hy hyx (hq.trans hQx) (le_of_not_ge hsmall)
    have hlarge : B*x*Real.exp (-(κ/2)*u) ≤ C*(E₁+E₂) := by
      rw [mul_assoc]
      exact (mul_le_mul hCB (relax hcκ hu) (by positivity) hC.le).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE₂) hC.le)
    exact ⟨hψ.trans hlarge,hθ.trans hlarge⟩

end AnalyticNumberTheory.PrimeDistribution

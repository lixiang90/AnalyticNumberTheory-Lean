import AnalyticNumberTheory.DirichletSeries.TranslatedRiesz

/-! # Lower bounds for Riesz means with nonnegative coefficients -/

noncomputable section

open Complex Real Finset MeasureTheory
namespace AnalyticNumberTheory.DirichletSeries

/-- Keeping just n=1 gives a lower bound for a translated Riesz sum when
the real parts of the coefficients are nonnegative. This holds at every order. -/
theorem first_term_le_positive_riesz_sum (a : ℕ → ℂ) (h₁ : a 1=1)
    (ha : ∀ n : ℕ, 0≤(a n).re) (k : ℕ) (β : ℝ) {Y : ℝ} (hY : 1≤Y) :
    (1-1/Y)^k ≤ (∑ n∈Icc 1 ⌊Y⌋₊,a n*(n:ℂ)^(-(β:ℂ))*(rieszCutoffWeight k Y n:ℂ)).re := by
  have hYp := zero_lt_one.trans_le hY
  let f (n : ℕ) : ℂ := a n*(n:ℂ)^(-(β:ℂ))*(rieszCutoffWeight k Y n:ℂ)
  change _≤(∑ n∈Icc 1 ⌊Y⌋₊,f n).re
  rw [Complex.re_sum]
  have hpos (n : ℕ) (hn : n∈Icc 1 ⌊Y⌋₊) : 0≤(f n).re := by
    have hny := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hYp.le)
    have hw : 0≤rieszCutoffWeight k Y n := pow_nonneg (sub_nonneg.mpr ((div_le_one hYp).mpr hny)) _
    dsimp only [f]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_neg,←Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (mul_nonneg (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hw
  have hm : 1∈Icc 1 ⌊Y⌋₊ := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hY)⟩
  simpa only [f,h₁,Nat.cast_one,Complex.one_cpow,one_mul,Complex.ofReal_re,rieszCutoffWeight] using single_le_sum hpos hm

/-- The vertical integral on the absolutely convergent line inherits the
first-term bound, with the normalization k!/(2π) from Riesz inversion. -/
theorem positive_translated_riesz_integral (a : ℕ → ℂ) (G : ℂ → ℂ)
    (hF : ∀ {s : ℂ}, 1<s.re → LSeriesSummable a s ∧ LSeries a s=G s)
    (h₁ : a 1=1) (ha : ∀ n : ℕ, 0≤(a n).re) {k : ℕ} (hk : 1≤k)
    {β Y : ℝ} (hβ : 0≤β) (hY : 1≤Y) :
    let line := fun v : ℝ =>
      let w := (2:ℂ)+(v:ℂ)*I
      G ((β:ℂ)+w)*(Y:ℂ)^w/rieszDenom k w
    Integrable line ∧ (1-1/Y)^k ≤ (((k.factorial:ℂ)/(2*π))*(∫ v : ℝ, line v)).re := by
  obtain ⟨hI,hS⟩ := translated_riesz_formula a G hF k hk (ρ:=(β:ℂ)) hβ (zero_lt_one.trans_le hY)
  exact ⟨hI,(first_term_le_positive_riesz_sum a h₁ ha k β hY).trans_eq (congrArg Complex.re hS).symm⟩

end AnalyticNumberTheory.DirichletSeries

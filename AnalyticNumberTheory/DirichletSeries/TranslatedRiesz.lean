import AnalyticNumberTheory.DirichletSeries.Perron

/-! # Riesz inversion for translated ordinary Dirichlet series -/

noncomputable section

open Complex Real Finset MeasureTheory
namespace AnalyticNumberTheory.DirichletSeries

private theorem twisted_term (c : ℕ → ℂ) (ρ w : ℂ) (n : ℕ) :
    LSeries.term (fun n : ℕ => c n*(n:ℂ)^(-ρ)) w n =
      LSeries.term c (ρ+w) n := by
  by_cases hn : n=0
  · subst n; simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,div_eq_mul_inv,div_eq_mul_inv,
    ←Complex.cpow_neg,←Complex.cpow_neg,mul_assoc,←Complex.cpow_add _ _ (by exact_mod_cast hn : (n:ℂ)≠0),neg_add]

/-- Compactly supported Riesz weight on positive integers up to Y. -/
def rieszCutoffWeight (k : ℕ) (Y : ℝ) (n : ℕ) : ℝ := (1-n/Y)^k

/-- Riesz inversion after translating any absolutely convergent Dirichlet
series by a complex parameter. The resulting finite sum has a real weight. -/
theorem translated_riesz_formula (c : ℕ → ℂ) (G : ℂ → ℂ)
    (hF : ∀ {s : ℂ}, 1<s.re → LSeriesSummable c s ∧ LSeries c s=G s)
    (k : ℕ) (hk : 1≤k) {ρ : ℂ} (hρ : 0≤ρ.re) {Y : ℝ} (hY : 0<Y) :
    let line := fun v : ℝ =>
      let w := (2:ℂ)+(v:ℂ)*I
      G (ρ+w)*(Y:ℂ)^w/rieszDenom k w
    Integrable line ∧ ((k.factorial:ℂ)/(2*π))*(∫ v : ℝ, line v) =
      ∑ n∈Icc 1 ⌊Y⌋₊,c n*(n:ℂ)^(-ρ)*(rieszCutoffWeight k Y n:ℂ) := by
  let a (n : ℕ) := c n*(n:ℂ)^(-ρ)
  have hsum : LSeriesSummable a (2:ℂ) := by
    have hre : 1<(ρ+2).re := by rw [Complex.add_re]; norm_num; linarith
    exact ((hF hre).1).congr (fun n => (twisted_term c ρ 2 n).symm)
  have h := riesz_perron_formula hk hY (c:=2) (by norm_num) hsum
  have hz (v : ℝ) : LSeries a ((2:ℂ)+(v:ℂ)*I)=
      G (ρ+(2+v*I)) := by
    have hre : 1<(ρ+(2+v*I)).re := by simp; linarith
    exact (tsum_congr (twisted_term c ρ (2+v*I))).trans (hF hre).2
  let F (v : ℝ) := let w := (2:ℂ)+(v:ℂ)*I
    G (ρ+w)*(Y:ℂ)^w/rieszDenom k w
  have hYc : (Y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hi (v : ℝ) :
      LSeries a ((2:ℂ)+(v:ℂ)*I)*(Y:ℂ)^((2:ℂ)+(v:ℂ)*I+k)/rieszDenom k ((2:ℂ)+(v:ℂ)*I) =
      (Y:ℂ)^k*F v := by
    dsimp [F]; rw [hz,Complex.cpow_add _ _ hYc,Complex.cpow_natCast]; ring
  simp only [Complex.ofReal_ofNat] at h
  simp_rw [hi] at h; rw [integral_const_mul] at h
  constructor
  · have hI := integrable_LSeries_riesz hk hY (c:=2) (by norm_num) hsum
    simp only [Complex.ofReal_ofNat] at hI
    simp_rw [hi] at hI
    exact (integrable_const_mul_iff (pow_ne_zero k hYc).isUnit F).mp hI
  change (k.factorial:ℂ)/(2*π)*(∫ v,F v)=_
  apply (mul_left_cancel₀ (pow_ne_zero k hYc))
  calc (Y:ℂ)^k*((k.factorial:ℂ)/(2*π)*(∫ v,F v)) =
        (k.factorial:ℂ)*(1/(2*π)*((Y:ℂ)^k*∫ v,F v)) := by ring
       _ = _ := by rw [h,Finset.mul_sum,Finset.mul_sum]; apply sum_congr rfl; intro n hn
                   dsimp only [a,rieszCutoffWeight]; push_cast
                   rw [show (Y:ℂ)^k*(c n*(n:ℂ)^(-ρ)*(1-(n:ℂ)/Y)^k) =
                     c n*(n:ℂ)^(-ρ)*((Y:ℂ)-(n:ℂ))^k by
                       rw [show (Y:ℂ)-(n:ℂ)=(Y:ℂ)*(1-(n:ℂ)/Y) by field_simp, mul_pow]; ring]
                   field_simp [show (k.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero k]

end AnalyticNumberTheory.DirichletSeries

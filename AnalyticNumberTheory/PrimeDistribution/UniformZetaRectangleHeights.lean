import AnalyticNumberTheory.PrimeDistribution.ExpandingPerronRectangles

/-! # A finite-height zeta Perron rectangle for each prescribed height -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

private theorem log_zeta_rectangle_size {T σ y : ℝ} (hT : 2 ≤ T)
    (hσ : σ ∈ Icc (perronLeftEdge T) 3) (hy : |y| ≤ T+1) :
    Real.log (‖(σ : ℂ)+y*I‖+3) ≤ 2*Real.log (T+3) := by
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ T)
  obtain ⟨hl,hr⟩ := hσ
  dsimp [perronLeftEdge] at hl
  have hσ' : |σ| ≤ 2*T+3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := Complex.norm_le_abs_re_add_abs_im ((σ : ℂ)+y*I)
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    add_im, mul_I_im, zero_add] at hh
  have hm : ‖(σ : ℂ)+y*I‖+3 ≤ (T+3)^2 := by nlinarith [sq_nonneg T]
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hm

/-- Each real height T at least two admits U in (T,T+1) with both horizontal lines
free of zeros. The logarithmic derivative costs O(log²(T+3)) on them and O(log(T+3))
on the negative odd vertical edge at depth ceil T. -/
theorem exists_uniform_zetaPerron_rectangle_height :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∃ U : ℝ, T < U ∧ U < T+1 ∧
      (∀ z : ℂ, |z.im| = U → riemannZeta z ≠ 0) ∧
      (∀ σ ∈ Icc (perronLeftEdge T) 3, ∀ y : ℝ, |y| = U →
        ‖logDeriv riemannZeta ((σ : ℂ)+y*I)‖ ≤ C*(Real.log (T+3))^2) ∧
      (∀ y : ℝ, |y| ≤ U → ‖logDeriv riemannZeta ((perronLeftEdge T : ℂ)+y*I)‖ ≤
        C*Real.log (T+3)) := by
  obtain ⟨c,hc,Hc⟩ := exists_good_T_avoiding_zeros
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_zeta_left_edges
  obtain ⟨B,hB,HB⟩ := norm_neg_logDeriv_zeta_avoiding_le
  let k := min c 1
  have hk : 0 < k := lt_min hc zero_lt_one
  let C := 10+A+B/k
  have hC₁ : 10+A ≤ C := le_add_of_nonneg_right (div_nonneg hB.le hk.le)
  have hC₂ : B/k ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T hT
  obtain ⟨U, hTU, hUT, H⟩ := Hc T hT
  let L := Real.log (T+3)
  let δ := k/L
  have hT₀ : 0 < T := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith : 0 < T+3)).mpr (by linarith [Real.exp_one_lt_d9])
  have hL₀ : 0 < L := by linarith
  have hlogT := Real.log_pos (by linarith : 1 < T)
  have hδ : 0 < δ := div_pos hk hL₀
  have hδ' : δ ≤ 1 := (div_le_one hL₀).mpr ((min_le_right c 1).trans hL)
  have hsep {z : ℂ} (hz : riemannZeta z=0) (h₀ : 0 < z.re) (h₁ : z.re < 1) :
      δ ≤ |abs z.im-U| :=
    ((div_le_div_of_nonneg_right (min_le_left c 1) hL₀.le).trans
      (div_le_div_of_nonneg_left hc.le hlogT (Real.log_le_log hT₀ (by linarith)))).trans (H z hz h₀ h₁)
  have hleft {σ y : ℝ} (hs : σ ∈ Icc (perronLeftEdge T) 3) (hy : |y| ≤ T+1)
      (hl : σ ≤ -1/2) (he : 1 ≤ |y| ∨ ∃ n : ℕ, σ = -(2*n+1 : ℝ)) :
      ‖logDeriv riemannZeta ((σ : ℂ)+y*I)‖ ≤ (10+A)*L := by
    have h := HA (s := (σ : ℂ)+y*I) (by simpa using hl) (by simpa using he)
    have hh := log_zeta_rectangle_size hT hs hy
    nlinarith only [h, hh, le_mul_of_one_le_right hA.le hL]
  refine ⟨U,hTU,hUT,?_,?_,?_⟩
  · intro z hzu hz
    have htriv : ¬ ∃ n : ℕ, z = -2*(n+1) := by
      rintro ⟨n, rfl⟩
      simp [Complex.mul_im] at hzu
      linarith
    obtain ⟨h₀,h₁⟩ := nontrivial_zero_re_mem_Ioo hz htriv
    have h := hsep hz h₀ h₁
    rw [hzu, sub_self, abs_zero] at h
    linarith
  · intro σ hs y hy
    by_cases hl : σ ≤ -1/2
    · have h := hleft hs (hy.le.trans hUT.le) hl (.inl (by linarith))
      calc
        _ ≤ (10+A)*L := h
        _ ≤ C*L := mul_le_mul_of_nonneg_right hC₁ hL₀.le
        _ ≤ C*L^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L-1)]) (by dsimp [C]; positivity)
    · have h := (HB σ y δ (le_of_not_ge hl) (by linarith [hs.2]) (by linarith) hδ hδ' (by
        intro z hz h₀ h₁
        apply (hsep hz h₀ h₁).trans
        rw [← hy]
        simpa only [abs_sub_comm] using abs_abs_sub_abs_le_abs_sub z.im y)).2
      rw [neg_div, norm_neg, ← logDeriv_apply] at h
      have hlg : Real.log (|y|+2) ≤ L := by
        apply Real.log_le_log (by positivity)
        linarith
      calc
        _ ≤ B*(1/δ)*L := h.trans (mul_le_mul_of_nonneg_left hlg (by positivity))
        _ = (B/k)*L^2 := by dsimp [δ]; field_simp
        _ ≤ C*L^2 := mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)
  · intro y hy
    have ha : perronLeftEdge T ≤ -1/2 := by dsimp [perronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) ⌈T⌉₊]
    have h := hleft (show perronLeftEdge T ∈ Icc (perronLeftEdge T) 3 from ⟨le_rfl,by linarith⟩)
      (hy.trans hUT.le) ha (.inr ⟨⌈T⌉₊,rfl⟩)
    exact h.trans (mul_le_mul_of_nonneg_right hC₁ hL₀.le)

end AnalyticNumberTheory.PrimeDistribution

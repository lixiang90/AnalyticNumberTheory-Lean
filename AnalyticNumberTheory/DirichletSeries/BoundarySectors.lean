import AnalyticNumberTheory.DirichletSeries.BoundaryAbel

/-! # Uniform ordinary convergence on closed sectors at a boundary point

Abel summation bounds every partial-sum tail in a sector by its size at the
vertex times the aperture factor. In particular the bound on a horizontal
real ray has factor one.
-/

noncomputable section

open Complex Filter Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries

private theorem re_lt_of_sector {s₀ s : ℂ} {K : ℝ} (hK : 1 ≤ K) (hne : s ≠ s₀)
    (hs : ‖s-s₀‖ ≤ K*(s.re-s₀.re)) : s₀.re < s.re := by
  by_contra! hle
  have hz := hs.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hK) (sub_nonpos.mpr hle))
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).not_ge hz

/-- Abel's bound for finite tails in a closed sector, including its vertex. -/
theorem norm_dirichletPartialSum_sub_le_on_sector (a : ℕ → ℂ) {s₀ s : ℂ} {K B : ℝ}
    (hK : 1 ≤ K) (hs : ‖s-s₀‖ ≤ K*(s.re-s₀.re)) {M N : ℕ} (hMN : M ≤ N)
    (hB : ∀ k ∈ Finset.Icc M N, ‖dirichletPartialSum a s₀ k - dirichletPartialSum a s₀ M‖ ≤ B) :
    ‖dirichletPartialSum a s N - dirichletPartialSum a s M‖ ≤ B*K := by
  have hB₀ := (norm_nonneg _).trans (hB M (Finset.left_mem_Icc.mpr hMN))
  rcases eq_or_ne s s₀ with rfl | hne
  · exact (hB N (Finset.right_mem_Icc.mpr hMN)).trans (le_mul_of_one_le_right hB₀ hK)
  · have hre := re_lt_of_sector hK hne hs
    exact (norm_dirichletPartialSum_sub_le_of_re_lt a hre hMN hB).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hre)).mpr hs) hB₀)

/-- A bound on all tails from one cutoff at the vertex also bounds the infinite remainder throughout the sector. -/
theorem DirichletConvergesAt.norm_dirichletSum_sub_partialSum_le_on_sector {a : ℕ → ℂ} {s₀ s : ℂ}
    (h₀ : DirichletConvergesAt a s₀) {K B : ℝ} (hK : 1 ≤ K) (hs : ‖s-s₀‖ ≤ K*(s.re-s₀.re))
    {M : ℕ} (hB : ∀ k ≥ M, ‖dirichletPartialSum a s₀ k - dirichletPartialSum a s₀ M‖ ≤ B) :
    ‖dirichletSum a s - dirichletPartialSum a s M‖ ≤ B*K := by
  have hc : DirichletConvergesAt a s := by
    rcases eq_or_ne s s₀ with rfl | hne
    · exact h₀
    · exact dirichletConvergesAt_of_re_lt_re h₀ (re_lt_of_sector hK hne hs)
  apply le_of_tendsto ((hc.tendsto.sub_const _).norm)
  filter_upwards [eventually_ge_atTop M] with N hMN
  exact norm_dirichletPartialSum_sub_le_on_sector a hK hs hMN (fun k hk => hB k (Finset.mem_Icc.mp hk).1)

/-- Ordinary convergence at the vertex implies uniform convergence on the entire closed sector. -/
theorem DirichletConvergesAt.tendstoUniformlyOn_dirichletPartialSum_sector {a : ℕ → ℂ} {s₀ : ℂ}
    (h₀ : DirichletConvergesAt a s₀) {K : ℝ} (hK : 1 ≤ K) :
    TendstoUniformlyOn (fun N s => dirichletPartialSum a s N) (dirichletSum a) atTop
      {s : ℂ | ‖s-s₀‖ ≤ K*(s.re-s₀.re)} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp h₀.cauchySeq (ε/2/K) (by positivity)
  filter_upwards [eventually_ge_atTop L] with M hM
  intro s hs
  rw [dist_eq_norm]
  apply (h₀.norm_dirichletSum_sub_partialSum_le_on_sector hK hs (B := ε/2/K) (fun k hk => ?_)).trans_lt
  · rw [div_mul_cancel₀ _ hK₀.ne']
    linarith
  · simpa only [dist_eq_norm] using (hL k (hM.trans hk) M hM).le

/-- Uniform convergence on the real ray starting at a real convergence point. -/
theorem DirichletConvergesAt.tendstoUniformlyOn_dirichletPartialSum_realRay {a : ℕ → ℂ} {σ₀ : ℝ}
    (h₀ : DirichletConvergesAt a (σ₀ : ℂ)) :
    TendstoUniformlyOn (fun (N : ℕ) (σ : ℝ) => dirichletPartialSum a (σ : ℂ) N)
      (fun σ : ℝ => dirichletSum a (σ : ℂ)) atTop (Ici σ₀) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp (h₀.tendstoUniformlyOn_dirichletPartialSum_sector
    (K := 1) le_rfl) ε hε
  filter_upwards [h] with N hN
  intro σ hσ
  apply hN (σ : ℂ)
  change ‖(σ : ℂ)-(σ₀ : ℂ)‖ ≤ 1*(σ-σ₀)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ), one_mul]

/-- A uniform bound for all truncations on a horizontal real ray from a bound at its endpoint. -/
theorem norm_dirichletPartialSum_le_on_realRay (a : ℕ → ℂ) {σ₀ σ B : ℝ} (hσ : σ₀ ≤ σ)
    (hB : ∀ N, ‖dirichletPartialSum a (σ₀ : ℂ) N‖ ≤ B) (N : ℕ) :
    ‖dirichletPartialSum a (σ : ℂ) N‖ ≤ B := by
  have hs : ‖(σ : ℂ)-(σ₀ : ℂ)‖ ≤ 1*((σ : ℂ).re-(σ₀ : ℂ).re) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_re,
      abs_of_nonneg (sub_nonneg.mpr hσ), one_mul]
  simpa only [dirichletPartialSum_zero, sub_zero, mul_one] using
    (norm_dirichletPartialSum_sub_le_on_sector a (K := 1) le_rfl hs (Nat.zero_le N)
      (B := B) (fun k _ => by simpa using hB k))

end AnalyticNumberTheory.DirichletSeries

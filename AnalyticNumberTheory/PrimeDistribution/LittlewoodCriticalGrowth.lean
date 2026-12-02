import AnalyticNumberTheory.PrimeDistribution.SelbergLocalLogarithm

/-! # Littlewood bounds on and near the critical line under RH -/

noncomputable section

open Complex Finset Set Filter
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

/-- In Selberg's local expansion, moving the observation point towards the critical
line decreases the real part of every logarithmic increment. Its imaginary part
stays bounded. An upper bound for all the distance ratios controls the full logarithm. -/
theorem horizontalLogZeta_components_le_of_cutoff (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ (Z : ZetaZeroEnumeration) {σ t u : ℝ}, 4 ≤ |t| → 2 ≤ u →
      Real.exp (4*u) ≤ Real.log |t| → 1/2 ≤ σ → σ ≤ 2 →
      riemannZeta ((σ : ℂ)+(t : ℂ)*I) ≠ 0 →
      let b := max σ (1/2+2/u)
      let S := Z.ordinateWindow t ((2/u)/8)
      (horizontalLogZeta σ t).re ≤ C*(Real.log |t|/u) ∧
      |(horizontalLogZeta σ t).im| ≤ C*(Real.log |t|/u) ∧
      ∀ k : ℝ, 0 ≤ k →
        (∀ n ∈ S, ‖(b : ℂ)+(t : ℂ)*I-Z.zero n‖ ≤ Real.exp k*‖(σ : ℂ)+(t : ℂ)*I-Z.zero n‖) →
        ‖horizontalLogZeta σ t‖ ≤ C*(1+k)*(Real.log |t|/u) := by
  obtain ⟨K, hK, HK⟩ := horizontalLogZeta_sub_normalized_window_le_of_rh hRH
  obtain ⟨B, hB, HB⟩ := selberg_horizontalLogZeta_and_window_le hRH
  let A := 1+2*Real.pi
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨K+B*A, by positivity, ?_⟩
  intro Z σ t u ht hu hscale hs hs₂ hζ
  let R := Real.log |t|/u
  let b := max σ (1/2+2/u)
  let S := Z.ordinateWindow t ((2/u)/8)
  let p (x : ℝ) : ℂ := (x : ℂ)+(t : ℂ)*I
  let q (n : ℕ) := Complex.log (p σ-Z.zero n)-Complex.log (p b-Z.zero n)
  let Q := ∑ n ∈ S, q n
  let H := horizontalLogZeta σ t
  have hR : 0 < R := div_pos (Real.log_pos (by linarith)) (two_pos.trans_le hu)
  have hcard : (S.card : ℝ) ≤ B*R := (HB Z ht hu hscale).1
  have herr : ‖H-Q‖ ≤ K*R := HK Z ht hu hscale hs hs₂ hζ
  have hterm (n : ℕ) : (q n).re ≤ 0 ∧ |(q n).im| ≤ 2*Real.pi ∧
      ∀ {k : ℝ}, ‖p b-Z.zero n‖ ≤ Real.exp k*‖p σ-Z.zero n‖ → ‖q n‖ ≤ k+2*Real.pi := by
    have hρ := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
    have hz : p σ-Z.zero n ≠ 0 := by
      intro he
      apply hζ
      change riemannZeta (p σ) = 0
      rw [sub_eq_zero.mp he]
      exact (mem_criticalStripZeros.mp (Z.mem_strip n)).1
    apply principal_log_sub_bounds hz
    apply norm_le_norm_of_re_le_on_horizontal
    · simpa [p, hρ] using sub_nonneg.mpr hs
    · simp [p, b]
    · simp [p]
  have hre : Q.re ≤ 0 := by
    rw [show Q.re = ∑ n ∈ S, (q n).re by simp [Q, Complex.re_sum]]
    exact Finset.sum_nonpos (fun n _ => (hterm n).1)
  have him : |Q.im| ≤ B*R*(2*Real.pi) := calc
    _ = |∑ n ∈ S, (q n).im| := by simp [Q, Complex.im_sum]
    _ ≤ ∑ n ∈ S, |(q n).im| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, 2*Real.pi := Finset.sum_le_sum (fun n _ => (hterm n).2.1)
    _ = (S.card : ℝ)*(2*Real.pi) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : H = (H-Q)+Q := by abel
  have h₀ : K*R ≤ (K+B*A)*R := mul_le_mul_of_nonneg_right (by linarith [mul_pos hB hA]) hR.le
  refine ⟨?_, ?_, ?_⟩
  · change H.re ≤ _
    rw [hsum, Complex.add_re]
    linarith only [(Complex.re_le_norm (H-Q)).trans herr, hre, h₀]
  · change |H.im| ≤ _
    rw [hsum, Complex.add_im]
    apply (abs_add_le ..).trans
    have h := add_le_add ((Complex.abs_im_le_norm _).trans herr) him
    dsimp only [A]
    linarith only [h, mul_nonneg hB.le hR.le]
  · intro k hk hratio
    have hq : ‖Q‖ ≤ B*R*(k+2*Real.pi) := calc
      _ ≤ ∑ n ∈ S, ‖q n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, (k+2*Real.pi) := Finset.sum_le_sum (fun n hn => (hterm n).2.2 (hratio n hn))
      _ = (S.card : ℝ)*(k+2*Real.pi) := by simp [mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    change ‖H‖ ≤ _
    rw [hsum]
    apply (norm_add_le _ _).trans
    apply (add_le_add herr hq).trans
    have hak : k+2*Real.pi ≤ A*(1+k) := by
      dsimp only [A]
      nlinarith only [mul_nonneg Real.pi_pos.le hk]
    have hk₁ : 1 ≤ 1+k := by linarith
    calc
      _ ≤ K*R*(1+k)+B*R*(A*(1+k)) := add_le_add
        (le_mul_of_one_le_right (mul_nonneg hK.le hR.le) hk₁)
        (mul_le_mul_of_nonneg_left hak (mul_nonneg hB.le hR.le))
      _ = _ := by ring

/-- With the inverse-log-log window, the real part and the absolute imaginary part
of the Euler-normalized logarithm are O(log |t| / log log |t|) at every regular
endpoint. A multiplicative bound on the distance ratios also bounds its norm. -/
theorem horizontalLogZeta_components_le_inverse_loglog (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T : ℝ, 4 ≤ T ∧ ∀ (Z : ZetaZeroEnumeration) {s : ℂ}, T ≤ |s.im| →
      1/2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0 →
      let m := Real.log (Real.log |s.im|)
      let b := max s.re (1/2+8/m)
      let S := Z.ordinateWindow s.im (1/m)
      (horizontalLogZeta s.re s.im).re ≤ C*(Real.log |s.im|/m) ∧
      |(horizontalLogZeta s.re s.im).im| ≤ C*(Real.log |s.im|/m) ∧
      ∀ k : ℝ, 0 ≤ k →
        (∀ n ∈ S, ‖(b : ℂ)+(s.im : ℂ)*I-Z.zero n‖ ≤ Real.exp k*‖s-Z.zero n‖) →
        ‖horizontalLogZeta s.re s.im‖ ≤ C*(1+k)*(Real.log |s.im|/m) := by
  obtain ⟨K, hK, HK⟩ := horizontalLogZeta_components_le_of_cutoff hRH
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) 8
  refine ⟨4*K, by positivity, max 4 T, le_max_left _ _, ?_⟩
  intro Z s ht hs hs₂ hζ
  let m := Real.log (Real.log |s.im|)
  let u := m/4
  have hm : 8 ≤ m := hT _ ((le_max_right _ _).trans ht)
  have hm₀ : 0 < m := by linarith
  have ht₄ : 4 ≤ |s.im| := (le_max_left _ _).trans ht
  have hℓ : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hu : 2 ≤ u := by dsimp only [u]; linarith
  have hscale : Real.exp (4*u) = Real.log |s.im| := by
    rw [show 4*u = m by dsimp [u]; ring, Real.exp_log hℓ]
  have hwidth : 2/u = 8/m := by dsimp only [u]; field_simp [hm₀.ne']; ring
  have hwin : (2/u)/8 = 1/m := by rw [hwidth]; ring
  have hquot : Real.log |s.im|/u = 4*(Real.log |s.im|/m) := by dsimp only [u]; ring
  have H := HK Z ht₄ hu hscale.le hs hs₂ (by rwa [Complex.re_add_im])
  dsimp only at H ⊢
  rw [hwin, hwidth, Complex.re_add_im, hquot] at H
  refine ⟨H.1.trans_eq (by ring), H.2.1.trans_eq (by ring), fun k hk hrat => ?_⟩
  exact (H.2.2 k hk hrat).trans_eq (by ring)

/-- Littlewood's conditional upper bound for |ζ| holds on the whole closed
half-strip, including its zeros. At regular points the same exponent bounds
the absolute argument obtained by horizontal continuation from the Euler branch. -/
theorem norm_riemannZeta_and_argument_critical_strip_of_rh (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T : ℝ, 4 ≤ T ∧ ∀ {s : ℂ}, T ≤ |s.im| → 1/2 ≤ s.re → s.re ≤ 2 →
      let B := C*(Real.log |s.im|/Real.log (Real.log |s.im|))
      ‖riemannZeta s‖ ≤ Real.exp B ∧
      (riemannZeta s ≠ 0 → |(horizontalLogZeta s.re s.im).im| ≤ B) := by
  obtain ⟨K, hK, T, hT, H⟩ := horizontalLogZeta_components_le_inverse_loglog hRH
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  refine ⟨K, hK, T, hT, ?_⟩
  intro s ht hs hs₂
  by_cases hz : riemannZeta s = 0
  · exact ⟨by simpa [hz] using (Real.exp_pos _).le, fun hn => (hn hz).elim⟩
  have hb := H Z ht hs hs₂ hz
  have h₄ := hT.trans ht
  have ht₀ : s.im ≠ 0 := fun h => by norm_num [h] at h₄
  have hζ : riemannZeta ((s.re : ℂ)+(s.im : ℂ)*I) ≠ 0 := by rwa [Complex.re_add_im]
  have he := exp_horizontalLogZeta hs₂ ht₀ (fun _ hx => riemannZeta_ne_zero_right_of_regular hRH hs hζ hx.1)
  rw [Complex.re_add_im] at he
  refine ⟨?_, fun _ => hb.2.1⟩
  rw [← he, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hb.1

/-- For every positive margin η/log log |t|, the Euler logarithm is bounded
by C (1 + log(1 + 8/η)) log |t| / log log |t|. Both the constant and the
height threshold are independent of η. -/
theorem norm_slitLogZeta_le_near_critical_line (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T : ℝ, 4 ≤ T ∧ ∀ {s : ℂ} {η : ℝ}, T ≤ |s.im| → 0 < η →
      1/2+η/Real.log (Real.log |s.im|) ≤ s.re → s.re ≤ 2 →
      ‖slitLogZeta hRH s‖ ≤ C*(1+Real.log (1+8/η))*(Real.log |s.im|/Real.log (Real.log |s.im|)) := by
  obtain ⟨K, hK, T, hT, H⟩ := horizontalLogZeta_components_le_inverse_loglog hRH
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  refine ⟨K, hK, T, hT, ?_⟩
  intro s η ht hη hs hs₂
  let m := Real.log (Real.log |s.im|)
  let b := max s.re (1/2+8/m)
  let w : ℂ := (b : ℂ)+(s.im : ℂ)*I
  have h₄ := hT.trans ht
  have hm : 0 < m := Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).mpr
    (Real.exp_one_lt_d9.trans (by linarith)))
  have ht₀ : s.im ≠ 0 := fun h => by norm_num [h] at h₄
  have hs₀ : 1/2 < s.re := (lt_add_of_pos_right _ (div_pos hη hm)).trans_le hs
  have hζ := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH s hs₀
  have hlog := horizontalLogZeta_eq_slitLogZeta hRH hs₀ hs₂ ht₀
  rw [Complex.re_add_im] at hlog
  rw [← hlog]
  have hk : 0 ≤ Real.log (1+8/η) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ)<8) hη])
  apply (H Z ht hs₀.le hs₂ hζ).2.2 _ hk
  intro n _
  have hρ := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
  have hdist : η/m ≤ ‖s-Z.zero n‖ := calc
    _ ≤ s.re-1/2 := by linarith only [hs]
    _ = (s-Z.zero n).re := by simp [hρ]
    _ ≤ _ := Complex.re_le_norm _
  have hσb : s.re ≤ b := le_max_left _ _
  have hb : b-s.re ≤ 8/m := sub_le_iff_le_add.mpr (max_le
    (by linarith [div_pos (by norm_num : (0:ℝ)<8) hm]) (by linarith))
  have hshift : ‖w-s‖ = b-s.re := by
    rw [show w-s = ((b-s.re : ℝ) : ℂ) by apply Complex.ext <;> simp [w],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσb)]
  have hmargin : 8/m ≤ (8/η)*‖s-Z.zero n‖ := calc
    _ = (8/η)*(η/m) := by field_simp [hη.ne', hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)
  have htri := norm_add_le (w-s) (s-Z.zero n)
  rw [sub_add_sub_cancel, hshift] at htri
  change ‖w-Z.zero n‖ ≤ Real.exp (Real.log (1+8/η))*‖s-Z.zero n‖
  rw [Real.exp_log (by positivity)]
  linarith only [htri, hb, hmargin]

/-- Above a margin of η/log log |t| the modulus of ζ is bounded on both sides.
The same exponent works uniformly for every positive η, with logarithmic dependence on 1/η. -/
theorem norm_riemannZeta_two_sided_near_critical_line (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T : ℝ, 4 ≤ T ∧ ∀ {s : ℂ} {η : ℝ}, T ≤ |s.im| → 0 < η →
      1/2+η/Real.log (Real.log |s.im|) ≤ s.re → s.re ≤ 2 →
      let B := C*(1+Real.log (1+8/η))*(Real.log |s.im|/Real.log (Real.log |s.im|))
      Real.exp (-B) ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ Real.exp B := by
  obtain ⟨K, hK, T, hT, H⟩ := norm_slitLogZeta_le_near_critical_line hRH
  refine ⟨K, hK, T, hT, ?_⟩
  intro s η ht hη hs hs₂
  have h₄ := hT.trans ht
  have hm : 0 < Real.log (Real.log |s.im|) := Real.log_pos
    ((Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith)))
  have hs₀ := (lt_add_of_pos_right _ (div_pos hη hm)).trans_le hs
  have hs₁ : s ≠ 1 := fun h => by norm_num [h] at h₄
  have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (H ht hη hs hs₂))
  dsimp only
  rw [← exp_slitLogZeta hRH hs₀ hs₁, Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr hb.1, Real.exp_le_exp.mpr hb.2⟩

end AnalyticNumberTheory.PrimeDistribution

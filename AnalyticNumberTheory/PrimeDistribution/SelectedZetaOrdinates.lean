import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmicSeparation
import AnalyticNumberTheory.PrimeDistribution.SelbergLocalLogarithm
import AnalyticNumberTheory.RiemannZeta.ZeroEnumeration

/-! # Common ordinates for the Euler logarithm across the critical half-strip -/

noncomputable section

open Complex Finset Set Filter
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

/-- At a height avoiding the zeros, a Selberg window bounds the full horizontal
logarithm by its logarithmic distances to those zeros, counted with multiplicity. -/
theorem norm_horizontalLogZeta_le_logarithmic_distances (hRH : RiemannHypothesisProp) :
    ∃ K > 0, ∀ (Z : ZetaZeroEnumeration) {σ t u : ℝ}, 4 ≤ |t| → 2 ≤ u →
      Real.exp (4*u) ≤ Real.log |t| → 1/2 ≤ σ → σ ≤ 2 →
      let d := (2/u)/8
      let S := Z.ordinateWindow t d
      (∀ n ∈ S, t ≠ (Z.zero n).im) →
      riemannZeta ((σ : ℂ)+(t : ℂ)*I) ≠ 0 ∧
      ‖horizontalLogZeta σ t‖ ≤ K*(Real.log |t|/u)+(S.card : ℝ)*(Real.log 3+2*Real.pi)+
        ∑ n ∈ S, -Real.log (|t-(Z.zero n).im|/(4*d)) := by
  obtain ⟨K, hK, H⟩ := horizontalLogZeta_sub_normalized_window_le_of_rh hRH
  refine ⟨K, hK, ?_⟩
  intro Z σ t u ht hu hscale hs hs₂
  let d := (2/u)/8
  let b := max σ (1/2+2/u)
  let S := Z.ordinateWindow t d
  let p (x : ℝ) : ℂ := (x : ℂ)+(t : ℂ)*I
  let γ (n : ℕ) := (Z.zero n).im
  let v (n : ℕ) := |t-γ n|/(4*d)
  let q (n : ℕ) := Complex.log (p σ-Z.zero n)-Complex.log (p b-Z.zero n)
  have hu₀ := two_pos.trans_le hu
  have hd : 0 < d := by dsimp only [d]; positivity
  have hσb : σ ≤ b := le_max_left _ _
  dsimp only
  intro havoids
  have hz : riemannZeta (p σ) ≠ 0 := by
    apply riemannZeta_ne_zero_right_of_regular hRH (σ := 1/2) le_rfl _ hs
    intro hzero
    have hz' : p (1/2) ∈ CriticalStripZeros := mem_criticalStripZeros.mpr
      ⟨hzero, by norm_num [p], by norm_num [p]⟩
    rw [← Z.range_zero] at hz'
    obtain ⟨n, hn⟩ := hz'
    have he : (Z.zero n).im = t := by rw [hn]; simp [p]
    exact havoids n (Z.mem_ordinateWindow.mpr (by rw [he, sub_self, abs_zero]; exact hd)) he.symm
  refine ⟨hz, ?_⟩
  have hh : ‖horizontalLogZeta σ t-∑ n ∈ S, q n‖ ≤ K*(Real.log |t|/u) := H Z ht hu hscale hs hs₂ hz
  have hb : b-σ ≤ 8*d := by
    rw [show 8*d=2/u by dsimp only [d]; ring]
    exact sub_le_iff_le_add.mpr (max_le (by linarith [div_pos two_pos hu₀]) (by linarith))
  have hshift : ‖p b-p σ‖ = b-σ := by
    rw [show p b-p σ = ((b-σ : ℝ) : ℂ) by simp [p], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hσb)]
  have hterm (n : ℕ) (hn : n ∈ S) : ‖q n‖ ≤ (Real.log 3+2*Real.pi)+ -Real.log (v n) := by
    have hγ : |t-γ n| < d := by simpa [γ, abs_sub_comm t] using Z.mem_ordinateWindow.mp hn
    have hγ₀ : 0 < |t-γ n| := abs_pos.mpr (sub_ne_zero.mpr (havoids n hn))
    have hv : 0 < v n := div_pos hγ₀ (by positivity)
    have hlow : |t-γ n| ≤ ‖p σ-Z.zero n‖ := by simpa [p, γ] using Complex.abs_im_le_norm (p σ-Z.zero n)
    have hρ := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
    have hmono : ‖p σ-Z.zero n‖ ≤ ‖p b-Z.zero n‖ := by
      apply norm_le_norm_of_re_le_on_horizontal
      · simpa [p, hρ] using sub_nonneg.mpr hs
      · simp [p, b]
      · simp [p]
    have hk : 8*d ≤ (3/v n-1)*‖p σ-Z.zero n‖ := by
      have he : 3/v n*|t-γ n| = 12*d := by dsimp only [v]; field_simp [hγ₀.ne', hd.ne']; ring
      have h₃ : 1 ≤ 3/v n := (le_div_iff₀ hv).mpr (by
        rw [one_mul]; exact (div_le_iff₀ (by positivity)).mpr (by linarith))
      apply le_trans _ (mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr h₃))
      linarith only [he, hγ.le, hd.le]
    have htri := norm_add_le (p b-p σ) (p σ-Z.zero n)
    rw [sub_add_sub_cancel, hshift] at htri
    have hr : ‖p b-Z.zero n‖ ≤ Real.exp (Real.log 3-Real.log (v n))*‖p σ-Z.zero n‖ := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hv]
      linarith only [htri, hb, hk]
    have hq := (principal_log_sub_bounds (norm_pos_iff.mp (hγ₀.trans_le hlow)) hmono).2.2 hr
    change ‖q n‖ ≤ _ at hq
    linarith only [hq]
  calc
    _ ≤ ‖horizontalLogZeta σ t-∑ n ∈ S, q n‖+‖∑ n ∈ S, q n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (horizontalLogZeta σ t-∑ n ∈ S, q n) (∑ n ∈ S, q n)
    _ ≤ K*(Real.log |t|/u)+∑ n ∈ S, ((Real.log 3+2*Real.pi)+ -Real.log (v n)) :=
      add_le_add hh ((norm_sum_le ..).trans (Finset.sum_le_sum hterm))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring

/-- A single ordinate within 1/(4u) of any sufficiently large positive or negative
height controls the Euler logarithm for every real part from one half to two.
The constant is uniform in the Selberg cutoff u. -/
theorem exists_ordinate_horizontalLogZeta_le_of_cutoff (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ {T u : ℝ}, 8 ≤ |T| → 4 ≤ u → Real.exp (4*u) ≤ Real.log (|T|-1) →
      let d := (2/u)/8
      ∃ t ∈ Icc T (T+d), ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 2 →
        riemannZeta ((σ : ℂ)+(t : ℂ)*I) ≠ 0 ∧
        ‖horizontalLogZeta σ t‖ ≤ C*(Real.log |t|/u) := by
  obtain ⟨K, hK, HK⟩ := norm_horizontalLogZeta_le_logarithmic_distances hRH
  obtain ⟨B, hB, HB⟩ := selberg_horizontalLogZeta_and_window_le hRH
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  let A := Real.log 3+2*Real.pi
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨K+4*B*(A+8)+1, by positivity, ?_⟩
  intro T u hT hu he
  let d := (2/u)/8
  let S := Z.ordinateWindow T (2*d)
  let γ (n : ℕ) := (Z.zero n).im
  have hu₀ : 0 < u := by linarith
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₁ : d ≤ 1 := by
    dsimp only [d]
    linarith [(div_le_one hu₀).mpr (show 2 ≤ u by linarith)]
  have hδ : (2/(u/2))/8 = 2*d := by dsimp only [d]; ring
  have heT : Real.exp (4*(u/2)) ≤ Real.log |T| := (Real.exp_le_exp.mpr (by linarith)).trans
    (he.trans (Real.log_le_log (by linarith) (by linarith)))
  have hcard := (HB Z (show 4 ≤ |T| by linarith) (show 2 ≤ u/2 by linarith) heT).1
  rw [hδ] at hcard
  obtain ⟨t, ht, hne, hlog⟩ := exists_point_logarithmic_separation S γ hd
    (fun _ hn => (Z.mem_ordinateWindow.mp hn).le)
  have hdist : |t-T| ≤ d := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hab := abs_sub_abs_le_abs_sub T t
  rw [abs_sub_comm T t] at hab
  have ht₄ : 4 ≤ |t| := by linarith
  have hscale := he.trans (Real.log_le_log (by linarith) (by linarith : |T|-1 ≤ |t|))
  let R := Real.log |t|/u
  have hR : 1 ≤ R := (one_le_div hu₀).mpr (by linarith [Real.add_one_le_exp (4*u)])
  have hcomp : Real.log |T| ≤ 2*Real.log |t| := by
    have hT₂ : |T| ≤ |t|^2 := by nlinarith [sq_nonneg (|t|-1)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |T|) hT₂
  have hc : (S.card : ℝ) ≤ 4*B*R := calc
    _ ≤ B*(Real.log |T|/(u/2)) := hcard
    _ ≤ B*((2*Real.log |t|)/(u/2)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hcomp (by positivity)) hB.le
    _ = _ := by dsimp only [R]; ring
  let W := Z.ordinateWindow t d
  have hsub : W ⊆ S := by
    intro n hn
    apply Z.mem_ordinateWindow.mpr
    have hg := Z.mem_ordinateWindow.mp hn
    have hh := abs_sub_le (Z.zero n).im t T
    linarith
  have hW : (W.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hsub
  have hloss : ∑ n ∈ W, -Real.log (|t-γ n|/(4*d)) ≤ 8*(S.card : ℝ)+1 := by
    apply le_trans _ hlog
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    exact neg_nonneg.mpr (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (hne n hn).2))
  refine ⟨t, ht, fun {σ} hs hs₂ => ?_⟩
  have hh := HK Z ht₄ (by linarith : 2 ≤ u) hscale hs hs₂
    (fun n hn => sub_ne_zero.mp (abs_pos.mp (hne n (hsub hn)).1))
  refine ⟨hh.1, hh.2.trans ?_⟩
  change K*R+(W.card : ℝ)*A+∑ n ∈ W, -Real.log (|t-γ n|/(4*d)) ≤ (K+4*B*(A+8)+1)*R
  have hwc := mul_le_mul_of_nonneg_right (hW.trans hc) hA
  linarith only [hloss, hwc, hc, hR]

/-- Under RH, each unit interval sufficiently far in either direction contains
one ordinate t at which the full Euler logarithm is O(log |t| / log log |t|)
uniformly on the closed half-strip. The same ordinate gives two-sided modulus bounds. -/
theorem exists_ordinate_horizontalLogZeta_and_modulus_of_rh (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T₀ > 0, ∀ T : ℝ, T₀ ≤ |T| → ∃ t ∈ Icc T (T+1), ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 2 →
      let B := C*(Real.log |t|/Real.log (Real.log |t|))
      ‖horizontalLogZeta σ t‖ ≤ B ∧
        Real.exp (-B) ≤ ‖riemannZeta ((σ : ℂ)+(t : ℂ)*I)‖ ∧
        ‖riemannZeta ((σ : ℂ)+(t : ℂ)*I)‖ ≤ Real.exp B := by
  obtain ⟨K, hK, H⟩ := exists_ordinate_horizontalLogZeta_le_of_cutoff hRH
  obtain ⟨U, hU⟩ := tendsto_atTop_atTop.mp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) 16
  refine ⟨8*K, by positivity, max 8 (U+1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro T hT
  let m := Real.log (Real.log (|T|-1))
  let u := m/4
  let d := (2/u)/8
  have h₈ : 8 ≤ |T| := (le_max_left _ _).trans hT
  have hm : 16 ≤ m := hU _ (by linarith [(le_max_right 8 (U+1)).trans hT] : U ≤ |T|-1)
  have hm₀ : 0 < m := by linarith
  have hu : 4 ≤ u := by dsimp only [u]; linarith
  have hu₀ : 0 < u := by linarith
  have hℓ : 0 < Real.log (|T|-1) := Real.log_pos (by linarith)
  have he : Real.exp (4*u) = Real.log (|T|-1) := by
    rw [show 4*u=m by dsimp only [u]; ring, Real.exp_log hℓ]
  have hd₁ : d ≤ 1 := by
    dsimp only [d]
    linarith [(div_le_one hu₀).mpr (show 2 ≤ u by linarith)]
  obtain ⟨t, ht, Ht⟩ := H h₈ hu he.le
  have ht' : t ∈ Icc T (T+1) := ⟨ht.1, ht.2.trans (add_le_add le_rfl hd₁)⟩
  have hd : |t-T| ≤ 1 := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have ha := abs_sub_abs_le_abs_sub t T
  have ha' := abs_sub_abs_le_abs_sub T t
  rw [abs_sub_comm T t] at ha'
  have ht₄ : 4 ≤ |t| := by linarith
  have ht₀ : t ≠ 0 := fun he => by norm_num [he] at ht₄
  have hlog₁ : 1 < Real.log |t| := (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_d9.trans (by linarith))
  have hlog₀ := zero_lt_one.trans hlog₁
  have hmt := Real.log_pos hlog₁
  have ht₂ : |t| ≤ (|T|-1)^2 := by nlinarith [sq_nonneg (|T|-3)]
  have hcomp : Real.log |t| ≤ 2*Real.log (|T|-1) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |t|) ht₂
  have hcomp' := Real.log_le_log hlog₀ hcomp
  rw [Real.log_mul (by norm_num) hℓ.ne'] at hcomp'
  have hmt' : Real.log (Real.log |t|) ≤ 2*m := by
    change Real.log (Real.log |t|) ≤ Real.log 2+m at hcomp'
    linarith only [hcomp', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), hm]
  have hr : Real.log |t|/u ≤ 8*(Real.log |t|/Real.log (Real.log |t|)) := by
    calc
      _ = (4*Real.log |t|)/m := by dsimp only [u]; ring
      _ ≤ (8*Real.log |t|)/Real.log (Real.log |t|) := (div_le_div_iff₀ hm₀ hmt).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hmt' hlog₀.le])
      _ = _ := by ring
  refine ⟨t, ht', fun {σ} hs hs₂ => ?_⟩
  have hh := Ht hs hs₂
  have hb := hh.2.trans (mul_le_mul_of_nonneg_left hr hK.le)
  rw [← mul_assoc, mul_comm K 8] at hb
  have heq := exp_horizontalLogZeta hs₂ ht₀
    (fun _ hx => riemannZeta_ne_zero_right_of_regular hRH hs hh.1 hx.1)
  have hparts := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  refine ⟨hb, ?_⟩
  rw [← heq, Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr hparts.1, Real.exp_le_exp.mpr hparts.2⟩

end AnalyticNumberTheory.PrimeDistribution

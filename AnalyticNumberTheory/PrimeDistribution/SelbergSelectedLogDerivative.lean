import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PoleSumSelection
import AnalyticNumberTheory.PrimeDistribution.SelbergLocalExpansion
import AnalyticNumberTheory.PrimeDistribution.SelbergOrdinateWindows

/-! # Simultaneous bounds for zeta and its logarithmic derivative at selected heights -/

noncomputable section

open Complex Finset Set Filter
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

/-- Under RH a single ordinate in an interval of length 1/(4u) controls both the
logarithmic derivative and the Euler-normalized logarithm at every point of the
closed half-strip. The constant is independent of the Selberg cutoff u. -/
theorem exists_ordinate_logDeriv_and_horizontalLogZeta_le_of_cutoff (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ {T u : ℝ}, 8 ≤ |T| → 4 ≤ u → Real.exp (4*u) ≤ Real.log (|T|-1) →
      let d := (2/u)/8
      ∃ t ∈ Icc T (T+d), ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 2 →
        let s := (σ : ℂ)+(t : ℂ)*I
        riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s/riemannZeta s‖ ≤ C*Real.log |t| ∧
          ‖horizontalLogZeta σ t‖ ≤ C*(Real.log |t|/u) := by
  obtain ⟨B, hB, HB⟩ := selberg_window_bounds_on_short_interval hRH
  obtain ⟨F, hF, HF⟩ := selberg_horizontalLogZeta_and_window_le hRH
  obtain ⟨K, hK, HK⟩ := norm_logDeriv_zeta_sub_window_le_of_cutoff hRH
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  let M := K+12400*(B+1)
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨F+3*M, by positivity, ?_⟩
  intro T u hT hu he
  let d := (2/u)/8
  let γ (n : ℕ) := (Z.zero n).im
  let S := Z.ordinateWindow T (2*d)
  have hu₀ : 0 < u := by linarith
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨t, ht, hne, Hsum⟩ := exists_point_window_poleSum_le S γ hd (fun _ hn => (Z.mem_ordinateWindow.mp hn).le)
  let W := Z.ordinateWindow t d
  let L := Real.log |t|
  let R := L/u
  obtain ⟨ht₄, hscale, hR, hcard, hsub⟩ := HB Z hT hu he t ht
  change 1 ≤ R at hR
  change (S.card : ℝ) ≤ B*R at hcard
  change W ⊆ S at hsub
  have ht₀ : t ≠ 0 := fun h => by norm_num [h] at ht₄
  have hL : 0 < L := Real.log_pos (by linarith)
  have haway (n : ℕ) (_ : n ∈ S) (hn : n ∉ W) : d ≤ |t-γ n| := by
    rw [abs_sub_comm t]
    exact le_of_not_gt (fun hh => hn (Z.mem_ordinateWindow.mpr hh))
  have hbudget : 3100*((S.card : ℝ)+1)/d ≤ 12400*(B+1)*L := calc
    _ ≤ 3100*(B*R+R)/d := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hcard hR) (by norm_num)) hd.le
    _ = _ := by dsimp only [R,d]; field_simp [hu₀.ne']; ring
  let p (σ : ℝ) : ℂ := (σ : ℂ)+(t : ℂ)*I
  let D (σ : ℝ) := deriv riemannZeta (p σ)/riemannZeta (p σ)
  let w := 1/2+2/u
  have hw : 1/2 < w := lt_add_of_pos_right _ (div_pos two_pos hu₀)
  have hw₂ : w ≤ 2 := by dsimp only [w]; linarith [(div_le_one hu₀).mpr (show 2 ≤ u by linarith)]
  have hr (x : ℝ) : (p x).re=x := by simp [p]
  have hi (x : ℝ) : (p x).im=t := by simp [p]
  have hζ (σ : ℝ) (hs : 1/2 ≤ σ) : riemannZeta (p σ) ≠ 0 :=
    riemannZeta_ne_zero_of_ordinate_window_avoiding hRH Z hs hd (fun n hn => hne n (hsub hn))
  have hD (σ : ℝ) (hs : 1/2 ≤ σ) (hs₂ : σ ≤ 2) : ‖D σ‖ ≤ M*L := by
    have hδ : (p w).re-1/2 = 2/u := by rw [hr]; dsimp only [w]; ring
    have hsum : ‖∑ n ∈ W, 1/(p σ-Z.zero n)‖ ≤ 12400*(B+1)*L := by
      have heq (n : ℕ) : p σ-Z.zero n = ((σ-1/2 : ℝ) : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I := by
        have hρ := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
        apply Complex.ext <;> simp [p, γ, hρ]
      simp_rw [heq]
      exact (Hsum W hsub haway (sub_nonneg.mpr hs)).trans hbudget
    have hh := HK Z (s := p σ) (w := p w) (by rwa [hr]) (by rwa [hr])
      (by rwa [hr]) (by rwa [hr]) ((hi σ).trans (hi w).symm) (by rwa [hi]) (by linarith : 1 ≤ u)
      (by rw [hδ, div_mul_cancel₀ _ hu₀.ne']) (by rw [hi]; exact (Real.exp_le_exp.mpr (by linarith)).trans hscale) (hζ _ hs)
    rw [hi, hδ] at hh
    change ‖D σ-∑ n ∈ W, 1/(p σ-Z.zero n)‖ ≤ K*L at hh
    have htri := norm_add_le (D σ-∑ n ∈ W, 1/(p σ-Z.zero n)) (∑ n ∈ W, 1/(p σ-Z.zero n))
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hh hsum).trans_eq (by dsimp only [M]; ring))
  refine ⟨t, ht, fun {σ} hs hs₂ => ⟨hζ _ hs, ?_, ?_⟩⟩
  · exact (hD _ hs hs₂).trans (mul_le_mul_of_nonneg_right (by linarith only [hM,hF]) hL.le)
  · let b := max σ w
    have hb : σ ≤ b := le_max_left _ _
    have hb₂ : b ≤ 2 := max_le hs₂ hw₂
    have hbδ : b-σ ≤ 2/u := sub_le_iff_le_add.mpr (max_le (by linarith [div_pos two_pos hu₀])
      (by dsimp only [w]; linarith))
    have hinc := horizontalLogZeta_sub hb hb₂ ht₀ (fun x hx => hζ x (hs.trans hx.1))
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=σ) (b:=b) (f:=D) (C:=M*L)
      (fun x hx => by
        rw [uIoc_of_le hb] at hx
        exact hD x (hs.trans hx.1.le) (hx.2.trans hb₂))
    change horizontalLogZeta b t-horizontalLogZeta σ t=∫ x in σ..b, D x at hinc
    rw [← hinc, abs_of_nonneg (sub_nonneg.mpr hb)] at hI
    have hbnd := (HF Z ht₄ (by linarith : 2 ≤ u) hscale).2 b (le_max_right _ _) hb₂
    change ‖horizontalLogZeta b t‖ ≤ F*R at hbnd
    calc
      _ = ‖horizontalLogZeta b t-(horizontalLogZeta b t-horizontalLogZeta σ t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖horizontalLogZeta b t‖+‖horizontalLogZeta b t-horizontalLogZeta σ t‖ := norm_sub_le _ _
      _ ≤ F*R+M*L*(2/u) := add_le_add hbnd (hI.trans (mul_le_mul_of_nonneg_left hbδ (mul_nonneg hM.le hL.le)))
      _ = (F+2*M)*R := by dsimp only [R]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hM]) (zero_le_one.trans hR)

/-- Under RH every sufficiently distant unit interval, on either side of zero,
contains one height giving a logarithmic derivative of size O(log |t|), a
logarithm of size O(log |t| / log log |t|), and the associated two-sided
modulus bounds, simultaneously on the entire closed half-strip. -/
theorem exists_ordinate_logDeriv_logZeta_and_modulus_of_rh (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T₀ > 0, ∀ T : ℝ, T₀ ≤ |T| → ∃ t ∈ Icc T (T+1), ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 2 →
      let s := (σ : ℂ)+(t : ℂ)*I
      let B := C*(Real.log |t|/Real.log (Real.log |t|))
      riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s/riemannZeta s‖ ≤ C*Real.log |t| ∧
      ‖horizontalLogZeta σ t‖ ≤ B ∧ Real.exp (-B) ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ Real.exp B := by
  obtain ⟨K, hK, H⟩ := exists_ordinate_logDeriv_and_horizontalLogZeta_le_of_cutoff hRH
  obtain ⟨T₀, hT₀, HU⟩ := exists_inverse_loglog_ordinate_cutoff
  refine ⟨8*K, by positivity, T₀, hT₀, ?_⟩
  intro T hT
  obtain ⟨h₈, u, hu, he, hd₁, hb⟩ := HU T hT
  obtain ⟨t, ht, Ht⟩ := H h₈ hu he.le
  have ht' : t ∈ Icc T (T+1) := ⟨ht.1, ht.2.trans (add_le_add le_rfl hd₁)⟩
  obtain ⟨ht₄, hr⟩ := hb t ht'
  have ht₀ : t ≠ 0 := fun h => by norm_num [h] at ht₄
  have hL : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
  refine ⟨t, ht', fun {σ} hs hs₂ => ?_⟩
  obtain ⟨hζ, hD, hlog⟩ := Ht hs hs₂
  have hnorm := hlog.trans (mul_le_mul_of_nonneg_left hr hK.le)
  rw [← mul_assoc, mul_comm K 8] at hnorm
  have heq := exp_horizontalLogZeta hs₂ ht₀
    (fun _ hx => riemannZeta_ne_zero_right_of_regular hRH hs hζ hx.1)
  have hparts := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  refine ⟨hζ, hD.trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) hL), hnorm, ?_⟩
  rw [← heq, Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr hparts.1, Real.exp_le_exp.mpr hparts.2⟩

end AnalyticNumberTheory.PrimeDistribution

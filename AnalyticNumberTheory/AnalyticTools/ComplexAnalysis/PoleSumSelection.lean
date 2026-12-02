import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RealPoleProducts
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmicSeparation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Selecting a height for the Cauchy transform of finitely many real atoms -/

noncomputable section

open Complex Finset Set Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

private theorem tail_le_center (N : ℕ) :
    let k := 128*(N+1)
    (22 : ℝ)^N/4^k ≤ Real.exp (-(8*(N : ℝ)+1))/2^(N+k) := by
  let k := 128*(N+1)
  have he : Real.exp (8*(N : ℝ)+1) ≤ (4 : ℝ)^(8*N+1) := calc
    _ = Real.exp (((8*N+1 : ℕ) : ℝ)*1) := by push_cast; ring_nf
    _ = (Real.exp 1)^(8*N+1) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
  change (22 : ℝ)^N/4^k ≤ Real.exp (-(8*(N : ℝ)+1))/2^(N+k)
  rw [Real.exp_neg, div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (32 : ℝ)^N*2^(N+k)*4^(8*N+1) := by
      gcongr
      norm_num
    _ = (2 : ℝ)^(5*N+(N+k)+2*(8*N+1)) := by
      rw [show (32 : ℝ) = 2^5 by norm_num, show (4 : ℝ) = 2^2 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ (2 : ℝ)^(2*k) := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
    _ = _ := by rw [pow_mul]; norm_num

private lemma exp_div_two_pow_pos (y : ℝ) (m : ℕ) : 0 < Real.exp y/(2 : ℝ)^m :=
  div_pos (Real.exp_pos _) (pow_pos two_pos _)

set_option maxRecDepth 4096 in
/-- For atoms in [-20,20], a rational product with those zeros and a pole at -1
attains its global boundary maximum at a zero-free ordinate in [-4,4].
Weights are represented by repeated indices. -/
theorem exists_boundary_max_regularizedPoleProduct {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ n ∈ S, |γ n| ≤ 20) :
    let m := S.card+128*(S.card+1)
    ∃ t ∈ Icc (-4 : ℝ) 4, (∀ n ∈ S, t ≠ γ n) ∧
      ∀ v : ℝ, ‖regularizedPoleProduct S γ m ((v : ℂ)*I)‖ ≤ ‖regularizedPoleProduct S γ m ((t : ℂ)*I)‖ := by
  let N := S.card
  let k := 128*(N+1)
  let m := N+k
  let F := regularizedPoleProduct S γ m
  let g (v : ℝ) := ‖F ((v : ℂ)*I)‖
  have hmod (v : ℝ) : g v = (∏ n ∈ S, |v-γ n|)/‖(v : ℂ)*I+1‖^m := by
    rw [show g v = ‖regularizedPoleProduct S γ m ((v : ℂ)*I)‖ by rfl, norm_regularizedPoleProduct]
    congr 1
    apply Finset.prod_congr rfl
    intro n _
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro v
    change ContinuousAt (fun v : ℝ => ‖F ((v : ℂ)*I)‖) v
    have ht' : ContinuousAt (fun w : ℝ => (w : ℂ)*I) v := by fun_prop
    have hF' : ContinuousAt F ((v : ℂ)*I) :=
      (differentiableAt_regularizedPoleProduct S γ m (by simp : 0 ≤ ((v : ℂ)*I).re)).continuousAt
    exact (hF'.comp (f := fun w : ℝ => (w : ℂ)*I) (x := v) ht').norm
  obtain ⟨r, hr, hsep⟩ := exists_radius_prod_distance_real S γ
  have hden : 1 ≤ ‖(r : ℂ)*I+1‖ := by simpa using Complex.re_le_norm ((r : ℂ)*I+1)
  have h₂ : ‖(r : ℂ)*I+1‖ ≤ 2 := by
    have htri := norm_add_le ((r : ℂ)*I) (1:ℂ)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_one,
      abs_of_nonneg (show 0 ≤ r by linarith [hr.1])] at htri
    linarith [hr.2]
  have hcenter : Real.exp (-(8*(N : ℝ)+1))/2^m ≤ g r := by
    rw [hmod]
    calc
      _ ≤ (∏ n ∈ S, |r-γ n|)/2^m := div_le_div_of_nonneg_right hsep (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
      _ ≤ _ := div_le_div_of_nonneg_left (Finset.prod_nonneg (fun n _ => abs_nonneg (r-γ n)))
        (pow_pos (zero_lt_one.trans_le hden) m) (pow_le_pow_left₀ (norm_nonneg _) h₂ m)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := g)
    (nonempty_Icc.mpr (by norm_num : (-4:ℝ) ≤ 4)) hc.continuousOn
  have hr' : r ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrmax : g r ≤ g t := hmax hr'
  have hpos : 0 < g t := (exp_div_two_pow_pos (-(8*(N : ℝ)+1)) m).trans_le (hcenter.trans hrmax)
  refine ⟨t, ht, ?_, ?_⟩
  · intro n hn he
    have hp : ∏ i ∈ S, |t-γ i| = 0 := Finset.prod_eq_zero hn (by simp [he])
    rw [hmod, hp, zero_div] at hpos
    exact hpos.false
  · intro v
    change g v ≤ g t
    by_cases hv : v ∈ Icc (-4 : ℝ) 4
    · exact hmax hv
    have hv₄ : 4 ≤ |v| := by
      by_contra! h
      exact hv ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    have hvD : 4 ≤ ‖(v : ℂ)*I+1‖ := hv₄.trans (by simpa using Complex.abs_im_le_norm ((v : ℂ)*I+1))
    calc
      _ ≤ (22 : ℝ)^N/‖(v : ℂ)*I+1‖^k := by
        simpa only [show (2:ℝ)+20 = 22 by norm_num] using
          norm_regularizedPoleProduct_le S γ (by norm_num) hγ k (z := (v : ℂ)*I) (by simp)
      _ ≤ (22 : ℝ)^N/4^k := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hvD k)
      _ ≤ Real.exp (-(8*(N : ℝ)+1))/2^m := tail_le_center N
      _ ≤ _ := hcenter.trans (hmax hr')

/-- For any finite family of ordinates in [-20,20], some t in [-4,4] avoids
them all and bounds the sum of simple fractions by 387(N+1) on the whole
closed inward ray. The estimate is uniform in the real displacement. -/
theorem exists_ordinate_poleSum_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ n ∈ S, |γ n| ≤ 20) :
    ∃ t ∈ Icc (-4 : ℝ) 4, (∀ n ∈ S, t ≠ γ n) ∧ ∀ {x : ℝ}, 0 ≤ x →
      ‖∑ n ∈ S, 1/((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)‖ ≤ 387*((S.card : ℝ)+1) := by
  let k := 128*(S.card+1)
  let m := S.card+k
  obtain ⟨t, ht, hne, hmax⟩ := exists_boundary_max_regularizedPoleProduct S γ hγ
  have hglob (z : ℂ) (hz : 0 ≤ z.re) : ‖regularizedPoleProduct S γ m z‖ ≤ (22 : ℝ)^S.card := by
    have hden : 1 ≤ ‖z+1‖ := by linarith [Complex.re_le_norm (z+1), show (z+1).re=z.re+1 by simp]
    apply (norm_regularizedPoleProduct_le S γ (by norm_num) hγ k hz).trans
    norm_num only
    exact div_le_self (by positivity) (one_le_pow₀ hden)
  let G (x : ℝ) := ‖∑ n ∈ S, 1/((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)‖
  have hb {x : ℝ} (hx : 0 < x) : G x ≤ 387*((S.card : ℝ)+1) := by
    apply (norm_poleSum_le_at_boundary_max S γ m hglob hmax hx).trans
    dsimp only [m, k]
    push_cast
    linarith
  refine ⟨t, ht, hne, fun {x} hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · have hc : ContinuousAt G 0 := by
      apply ContinuousAt.norm
      apply tendsto_finsetSum
      intro n hn
      apply continuousAt_const.div ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub continuousAt_const)
      intro he
      have h := congrArg Complex.im he
      simp at h
      exact hne n hn (by linarith)
    have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
    exact le_of_tendsto (hc.continuousWithinAt (s := Ioi 0)) (hy.mono (fun _ h => hb h))
  · exact hb hx

/-- For ordinates within 2d of T, choose t in [T,T+d] once for every real
displacement x ≥ 0. One may discard any poles at distance at least d from t;
the remaining Cauchy sum has size at most 3100(N+1)/d. -/
theorem exists_point_window_poleSum_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {T d : ℝ} (hd : 0 < d) (hγ : ∀ n ∈ S, |γ n-T| ≤ 2*d) :
    ∃ t ∈ Icc T (T+d), (∀ n ∈ S, t ≠ γ n) ∧ ∀ (W : Finset ι), W ⊆ S →
      (∀ n ∈ S, n ∉ W → d ≤ |t-γ n|) → ∀ {x : ℝ}, 0 ≤ x →
      ‖∑ n ∈ W, 1/((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)‖ ≤ 3100*((S.card : ℝ)+1)/d := by
  classical
  let h := d/8
  let c := T+d/2
  let a (n : ι) := (γ n-c)/h
  have hh : 0 < h := by dsimp only [h]; positivity
  have ha (n : ι) (hn : n ∈ S) : |a n| ≤ 20 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hγ n hn)
    change |(γ n-c)/h| ≤ 20
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
    dsimp only [c, h]
    constructor <;> linarith
  obtain ⟨r, hr, hrne, H⟩ := exists_ordinate_poleSum_le S a ha
  let t := c+h*r
  have ht : t ∈ Icc T (T+d) := by
    have hl := mul_le_mul_of_nonneg_left hr.1 hh.le
    have hu := mul_le_mul_of_nonneg_left hr.2 hh.le
    dsimp only [h,t,c] at *
    constructor <;> linarith
  have hn (n : ι) (hn : n ∈ S) : t ≠ γ n := by
    intro he
    apply hrne n hn
    apply (eq_div_iff hh.ne').mpr
    dsimp only [t] at he
    linarith
  refine ⟨t, ht, hn, ?_⟩
  intro W hW haway x hx
  let q (n : ι) : ℂ := 1/((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)
  have hsum : ∑ n ∈ S, q n = (h : ℂ)⁻¹*∑ n ∈ S,
      1/(((x/h : ℝ) : ℂ)+(r : ℂ)*I-(a n : ℂ)*I) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have he : (x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I =
        (h : ℂ)*(((x/h : ℝ) : ℂ)+(r : ℂ)*I-(a n : ℂ)*I) := by
      dsimp only [t,a]
      push_cast
      field_simp [hh']
      ring
    dsimp only [q]
    rw [he, one_div, mul_inv_rev, one_div, mul_comm]
  have hfull : ‖∑ n ∈ S, q n‖ ≤ 3096*((S.card : ℝ)+1)/d := by
    rw [hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    apply (mul_le_mul_of_nonneg_left (H (div_nonneg hx hh.le)) (inv_nonneg.mpr hh.le)).trans_eq
    dsimp only [h]
    ring
  have hout : ‖∑ n ∈ S \ W, q n‖ ≤ (S.card : ℝ)/d := calc
    _ ≤ ∑ n ∈ S \ W, ‖q n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S \ W, 1/d := by
      apply Finset.sum_le_sum
      intro n hn'
      obtain ⟨hs, hw⟩ := Finset.mem_sdiff.mp hn'
      have hi := Complex.abs_im_le_norm ((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hi
      dsimp only [q]
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hd ((haway n hs hw).trans hi)
    _ = ((S \ W).card : ℝ)/d := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s:=S) (t:=W))) hd.le
  have heq := Finset.sum_sdiff (f := q) hW
  change ‖∑ n ∈ W, q n‖ ≤ _
  rw [show (∑ n ∈ W, q n) = (∑ n ∈ S, q n)-(∑ n ∈ S \ W, q n) by rw [← heq]; abel]
  apply (norm_sub_le _ _).trans ((add_le_add hfull hout).trans ?_)
  rw [← add_div, div_le_div_iff_of_pos_right hd]
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

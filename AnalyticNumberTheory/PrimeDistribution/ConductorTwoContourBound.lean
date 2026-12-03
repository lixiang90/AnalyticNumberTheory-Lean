import AnalyticNumberTheory.PrimeDistribution.MaximalCharacterContourBound
import AnalyticNumberTheory.PrimeDistribution.ConductorRegularContourMean
import AnalyticNumberTheory.PrimeDistribution.ConductorPrimeTailMean

/-! # Dyadic conductor estimates for maximal prime sums by the two-contour method -/

noncomputable section
open Finset Complex Real MeasureTheory
open scoped Classical
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.PrimeDistribution

/-- A fixed vertical weight can be integrated before or after the finite
reciprocal-totient conductor mean. -/
theorem conductorBlockMean_weighted_integral (Q R : ℕ) (w : ℝ → ℝ)
    (f : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ → ℝ)
    (hi : ∀ p ∈ conductorBlockCharacters Q R, Integrable (fun t : ℝ => w t*f p t)) :
    conductorBlockMean Q R (fun p => ∫ t : ℝ, w t*f p t) =
      ∫ t : ℝ, w t*conductorBlockMean Q R (fun p => f p t) := by
  simp only [conductorBlockMean,mul_sum,mul_left_comm (w _)]
  rw [integral_finsetSum (conductorBlockCharacters Q R) (f:=fun p t => (p.1.totient : ℝ)⁻¹*(w t*f p t)) (fun p hp => (hi p hp).const_mul ((p.1.totient : ℝ)⁻¹))]
  simp only [integral_const_mul]

/-- Averaging the maximal norm integrals keeps the two common weights and
allows endpoints to vary separately for every character. -/
theorem conductor_maximal_prime_le_integrals {Q R A X : ℕ} (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hX : 1 ≤ X)
    {x : ℝ} (hx : 0 ≤ x) (hxX : ⌊x⌋₊ ≤ X) :
    let H := 2*(X : ℝ)+1
    let e := fun (p : (q : ℕ) × DirichletCharacter ℂ q) (t : ℝ) => ‖familyPrimeRegular p A ((1/2 : ℂ)+t*I)‖
    let b := fun (p : (q : ℕ) × DirichletCharacter ℂ q) (t : ℝ) => ‖primeContourTailPart p.2 A A X ((1 : ℂ)+t*I)‖
    conductorBlockMean Q R (fun p => maximalPsiCharNorm x p.2) ≤
      3*Real.sqrt X*(∫ t : ℝ, sharpPerronWeight (1/2) H t*conductorBlockMean Q R (fun p => e p t)) +
      3*(X : ℝ)*(∫ t : ℝ, sharpPerronWeight 1 H t*conductorBlockMean Q R (fun p => b p t)) := by
  intro H e b
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have row (p : (q : ℕ) × DirichletCharacter ℂ q) (hp : p ∈ conductorBlockCharacters Q R) :
      Integrable (fun t : ℝ => sharpPerronWeight (1/2) H t*e p t) ∧
      Integrable (fun t : ℝ => sharpPerronWeight 1 H t*b p t) ∧
      maximalPsiCharNorm x p.2 ≤ 3*Real.sqrt X*(∫ t : ℝ, sharpPerronWeight (1/2) H t*e p t) +
        3*(X : ℝ)*(∫ t : ℝ, sharpPerronWeight 1 H t*b p t) := by
    obtain ⟨q,χ⟩ := p
    obtain ⟨hmem,hprim⟩ := mem_sigma.mp hp
    have hlt := (mem_Ioc.mp hmem).1
    change Q < q at hlt
    have hq : 2 ≤ q := by omega
    haveI : NeZero q := ⟨by omega⟩
    have hc : χ.conductor=q := (mem_filter.mp hprim).2
    have hn : χ≠1 := by intro H;rw [H,DirichletCharacter.conductor_one] at hc;omega
    have one := logSmoothedPsiChar_two_contours_fixed hq hn (U:=A) hA zero_lt_one (by simpa using hX : ⌊(1 : ℝ)⌋₊ ≤ X)
    have i₁ := integrable_sharpPerronWeight_mul_norm _ (by norm_num : (0 : ℝ) < 1/2) hH one.1
    have i₂ := integrable_sharpPerronWeight_mul_norm _ zero_lt_one hH one.2.1
    have bound := maximalPsiCharNorm_le_two_contours hq hn (U:=A) hA hX hx hxX
    simpa only [e,b,familyPrimeRegular_eq,H,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      And.intro i₁ (And.intro i₂ bound)
  apply (conductorBlockMean_mono (fun p hp => (row p hp).2.2)).trans_eq
  rw [conductorBlockMean_add,conductorBlockMean_const_mul,conductorBlockMean_const_mul,
    conductorBlockMean_weighted_integral Q R _ e (fun p hp => (row p hp).1),
    conductorBlockMean_weighted_integral Q R _ b (fun p hp => (row p hp).2.1)]

/-- On Q < q ≤ R ≤ 2Q, the exact two-contour representation bounds the
maximal primitive mean by a critical term and a long bilinear tail.
The square-root cost of D trades against a full inverse D on the right. -/
theorem primitive_dyadic_mean_by_contours : ∃ C : ℝ, 0 < C ∧ ∀ {Q R D X : ℕ} {x : ℝ},
    1 ≤ D → D ≤ Q → Q ≤ X → R ≤ 2*Q → 0 ≤ x → ⌊x⌋₊ ≤ X →
    let L := 1+Real.log X
    conductorBlockMean Q R (fun p => maximalPsiCharNorm x p.2) ≤
      C*(Real.sqrt X*Q*Real.sqrt D*L^4+(X : ℝ)*L^5/D) := by
  obtain ⟨C,hC,crit⟩ := conductor_regular_integral_mean
  obtain ⟨K,hK,mass⟩ := sharpPerronWeight_integral
  refine ⟨3*C+360*K,by positivity,?_⟩
  intro Q R D X x hD hDQ hQX hR hx hxX L
  have hQ := hD.trans hDQ
  have hX := hQ.trans hQX
  let H := 2*(X : ℝ)+1
  have hH : 2 ≤ H := by dsimp only [H];linarith only [(Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X)]
  have hl : 0 ≤ L := by dsimp only [L]; positivity
  have hD₀ : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases hR₁ : 1 ≤ R
  · have hi := (crit hD hDQ hQX hR₁ hR).2
    let W := sharpPerronWeight 1 H
    let b (t : ℝ) := conductorBlockMean Q R (fun p => ‖primeContourTailPart p.2 (Q*D) (Q*D) X ((1 : ℂ)+t*I)‖)
    have hb (t : ℝ) : b t ≤ 40*L^4/D := conductor_prime_tail_dyadic hD hDQ hR hX (by simp)
    have hW (t : ℝ) : 0 ≤ W t := sharpPerronWeight_nonneg (by linarith : 0 ≤ H) _ _
    obtain ⟨iW,vW⟩ := mass (σ:=1) (by norm_num) hH
    have hscale : 0 ≤ 40*L^4/(D : ℝ) := by positivity
    have hright : (∫ t : ℝ, W t*b t) ≤ 120*K*L^5/D := by
      have hn (t : ℝ) : 0 ≤ W t*b t := mul_nonneg (hW t) (sum_nonneg fun _ _ => by positivity)
      apply (integral_mono_of_nonneg (ae_of_all _ hn) (iW.mul_const (40*L^4/(D : ℝ)))
        (ae_of_all _ fun t => mul_le_mul_of_nonneg_left (hb t) (hW t))).trans
      rw [integral_mul_const]
      have hh := (contour_height_logs hX hQX hR₁ hR).1
      exact (mul_le_mul_of_nonneg_right (vW.trans (mul_le_mul_of_nonneg_left hh hK.le)) hscale).trans_eq (by ring)
    apply (conductor_maximal_prime_le_integrals hQ (Nat.mul_pos hQ hD) hX hx hxX).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3*Real.sqrt X))
      (mul_le_mul_of_nonneg_left hright (by positivity : 0 ≤ 3*(X : ℝ)))).trans
    change 3*Real.sqrt X*(C*Q*Real.sqrt D*L^4)+3*(X : ℝ)*(120*K*L^5/D) ≤ _
    let u := Real.sqrt X*Q*Real.sqrt D*L^4
    let v := (X : ℝ)*L^5/D
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hv : 0 ≤ v := by dsimp only [v]; positivity
    calc _ = (3*C)*u+(360*K)*v := by dsimp only [u,v];ring
         _ ≤ (3*C+360*K)*u+(3*C+360*K)*v := add_le_add
           (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hu)
           (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv)
         _ = _ := by dsimp only [u,v];ring
  · have hr : R=0 := by omega
    simp only [conductorBlockMean_eq_sum,hr,Finset.Ioc_eq_empty_of_le (Nat.zero_le Q),sum_empty]
    positivity

end AnalyticNumberTheory.PrimeDistribution

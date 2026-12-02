import AnalyticNumberTheory.DirichletLFunctions.ConductorEulerDerivative
import AnalyticNumberTheory.RiemannZeta.HighLogDerivative

/-! # The pole and the height error for the principal logarithmic derivative -/

noncomputable section

open Complex Real Filter
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Removing the Euler factors of the principal character changes the zeta
logarithmic derivative by at most a double logarithm of the level. -/
theorem norm_logDeriv_principal_sub_zeta {q : ℕ} [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    ‖logDeriv (1 : DirichletCharacter ℂ q).LFunction s - logDeriv riemannZeta s‖ ≤
      2*(Real.log (Real.log ((q:ℝ)+2)) + mertensOneBound + 1) := by
  let χ : DirichletCharacter ℂ q := 1
  let _ := neZero_conductor χ
  have h := norm_logDeriv_sub_primitive_le_loglog χ hs (.inr hn)
  have htriv {d : ℕ} [NeZero d] (hd : d=1) (ψ : DirichletCharacter ℂ d) : ψ.LFunction=riemannZeta := by
    subst d; exact DirichletCharacter.LFunction_modOne_eq
  rwa [htriv (ψ:=χ.primitiveCharacter) (show χ.conductor=1 from DirichletCharacter.conductor_one)] at h

/-- Uniform pole subtraction throughout any bounded height interval, including
the line Re s = 1 away from the pole itself. -/
theorem principal_logDeriv_remainder_bounded_height (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] {s : ℂ}, 1 ≤ s.re → |s.im| ≤ T → s ≠ 1 →
      ‖logDeriv (1 : DirichletCharacter ℂ q).LFunction s + (s-1)⁻¹‖ ≤
        2*Real.log (Real.log ((q:ℝ)+2))+D := by
  obtain ⟨b,C,hb,_,hC,H⟩ := norm_logDeriv_riemannZeta_add_sub_one_le
  let D := 2*(mertensOneBound+1)+C*(Real.log (T+2))^2
  refine ⟨D,by dsimp [D]; positivity [mertensOneBound_pos],?_⟩
  intro q _ s hs ht hn
  have hz := H (σ:=s.re) (t:=s.im) (by rwa [Complex.re_add_im])
    (show 1-b/Real.log (|s.im|+2) ≤ s.re by linarith [div_pos hb (Real.log_pos (by linarith [abs_nonneg s.im] : 1 < |s.im|+2))])
  rw [Complex.re_add_im,one_div,←logDeriv_apply] at hz
  have hl := Real.log_le_log (by positivity : 0 < |s.im|+2) (add_le_add_left ht 2)
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg s.im] : 1 ≤ |s.im|+2)) hl 2
  have hd := norm_logDeriv_principal_sub_zeta (q:=q) hs hn
  have he : logDeriv (1 : DirichletCharacter ℂ q).LFunction s + (s-1)⁻¹ =
      (logDeriv (1 : DirichletCharacter ℂ q).LFunction s - logDeriv riemannZeta s) +
        (logDeriv riemannZeta s + (s-1)⁻¹) := by ring
  rw [he]
  dsimp only [D]
  exact (norm_add_le ..).trans (by linarith only [hz,hd,mul_le_mul_of_nonneg_left hsq hC.le])

/-- A uniform norm bound for the pole-subtracted logarithmic derivative of
every principal character. The error separates the double logarithm of the
level from log(|t|+3)/log log(|t|+3) at every height. -/
theorem principal_logDeriv_remainder_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] {s : ℂ}, 1 ≤ s.re → s ≠ 1 →
      ‖logDeriv (1 : DirichletCharacter ℂ q).LFunction s + (s-1)⁻¹‖ ≤
        2*Real.log (Real.log ((q:ℝ)+2)) +
        C*Real.log (|s.im|+3)/Real.log (Real.log (|s.im|+3)) := by
  obtain ⟨A,hA,H⟩ := norm_logDeriv_riemannZeta_high_le_log_div_loglog
  obtain ⟨U,hU⟩ := eventually_atTop.mp (H.and ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1))
  let T := max 4 U
  have hT : 4 ≤ T := le_max_left ..
  obtain ⟨D,hD,J⟩ := principal_logDeriv_remainder_bounded_height T (by linarith)
  let C := D+2*A+2*(mertensOneBound+1)+1
  refine ⟨C,by dsimp [C]; positivity [mertensOneBound_pos],?_⟩
  intro q _ s hs hn
  let u := |s.im|
  let X := Real.log (u+3)
  let F := X/Real.log X
  have hu : 0 ≤ u := abs_nonneg _
  have hX : 1 < X := (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have hx : 0 < Real.log X := Real.log_pos hX
  have hF : 1 ≤ F := (le_div_iff₀ hx).mpr (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hX)])
  change _ ≤ 2*Real.log (Real.log ((q:ℝ)+2))+C*X/Real.log X
  rw [mul_div_assoc]
  change _ ≤ 2*Real.log (Real.log ((q:ℝ)+2))+C*F
  by_cases ht : u ≤ T
  · apply (J q hs ht hn).trans
    have hDC : D ≤ C := by dsimp [C]; linarith [mertensOneBound_pos]
    linarith only [(le_mul_of_one_le_right hD.le hF).trans (mul_le_mul_of_nonneg_right hDC (by linarith : 0≤F))]
  · have hu4 : 4 ≤ u := hT.trans (le_of_not_ge ht)
    obtain ⟨hζ,hl₁⟩ := hU u ((le_max_right ..).trans (le_of_not_ge ht))
    let L := Real.log u
    let l := Real.log L
    change 1 ≤ l at hl₁
    have hL : 0 < L := Real.log_pos (by linarith)
    have hl : 0 < l := by linarith
    have hLX : L ≤ X := Real.log_le_log (by linarith) (by linarith)
    have hX₂ : X ≤ 2*L := by
      have h := Real.log_le_log (by positivity : 0<u+3) (by nlinarith : u+3≤u^2)
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have h₂ := Real.log_le_log (zero_lt_one.trans hX) hX₂
    rw [Real.log_mul (by norm_num) hL.ne'] at h₂
    have hll : Real.log X ≤ 2*l := by dsimp only [l] at hl₁ ⊢; linarith only [h₂,hl₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hratio : L/l ≤ 2*F := by
      calc
        _ = 2 * (L/(2*l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (zero_lt_one.trans hX).le hLX hx hll) (by norm_num)
    have hhigh := hζ s rfl hs
    change ‖logDeriv riemannZeta s‖ ≤ A*L/l at hhigh
    rw [mul_div_assoc] at hhigh
    have hp : ‖(s-1)⁻¹‖ ≤ 1 := by
      rw [norm_inv,←one_div]
      have h := Complex.abs_im_le_norm (s-1)
      simp only [sub_im,one_im,sub_zero] at h
      change u ≤ ‖s-1‖ at h
      exact (div_le_one (by linarith)).mpr (by linarith)
    have he : logDeriv (1 : DirichletCharacter ℂ q).LFunction s + (s-1)⁻¹ =
      (logDeriv (1 : DirichletCharacter ℂ q).LFunction s-logDeriv riemannZeta s) +
        (logDeriv riemannZeta s+(s-1)⁻¹) := by ring
    rw [he]
    apply (norm_add_le ..).trans
    have hd := norm_logDeriv_principal_sub_zeta (q:=q) hs hn
    have hnorm := norm_add_le (logDeriv riemannZeta s) ((s-1)⁻¹)
    have hm : 0 ≤ 2*(mertensOneBound+1)+1 := by positivity [mertensOneBound_pos]
    dsimp only [C]
    linarith only [hnorm,hd,hhigh,hp,mul_le_mul_of_nonneg_left hratio hA.le,
      le_mul_of_one_le_right hm hF,mul_nonneg hD.le (show 0≤F by linarith)]

end AnalyticNumberTheory.DirichletLFunctions

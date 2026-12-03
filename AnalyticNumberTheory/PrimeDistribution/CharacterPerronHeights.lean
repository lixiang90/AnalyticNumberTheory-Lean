import AnalyticNumberTheory.PrimeDistribution.CharacterRectangleZeros
import AnalyticNumberTheory.DirichletLFunctions.HalfIntegerLogDerivative
import AnalyticNumberTheory.DirichletLFunctions.SymmetricGoodOrdinates

/-! # Simultaneous good heights for the expanding primitive Perron rectangles -/

noncomputable section

open Complex Set Filter
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

private theorem rectangle_log_bound {q n : ℕ} [NeZero q] (hn : 4 ≤ n) (hq : q ≤ n)
    {σ y : ℝ} (hs : σ ∈ Icc (characterPerronLeftEdge n) 2) (hy : |y| ≤ (n : ℝ)+1) :
    Real.log ((q : ℝ)*(‖(σ : ℂ)+y*I‖+2)) ≤ 3*Real.log n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hs' : |σ| ≤ 2*n+1 := by
    obtain ⟨hl,hr⟩ := hs
    dsimp [characterPerronLeftEdge] at hl
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := Complex.norm_le_abs_re_add_abs_im ((σ : ℂ)+y*I)
  simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,zero_add] at hh
  have hw : ‖(σ : ℂ)+y*I‖+2 ≤ 3*n+4 := by linarith
  have hpoly : 3*(n : ℝ)+4 ≤ (n : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-4 by linarith) (show 0≤(n:ℝ)+1 by positivity)]
  have harg : (q : ℝ)*(‖(σ : ℂ)+y*I‖+2) ≤ (n : ℝ)^3 := by
    calc _ ≤ (n : ℝ)*n^2 := mul_le_mul hq' (hw.trans hpoly) (by positivity) (by positivity)
         _ = _ := by ring
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) harg

/-- Each integer unit interval supplies both horizontal sides of a rectangle with left
abscissa −2n−1/2. The two horizontal logarithmic derivatives cost O(log² n), and the
left derivative O(log n), eventually for every fixed primitive character. -/
theorem exists_characterPerron_rectangle_heights {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ (t : ℕ → ℝ) (C : ℝ), 0 < C ∧ (∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) ∧
      (∀ n : ℕ, ∀ z ∈ criticalStripZeroFinset χ (-(t n)) (t n), |z.im| ≠ t n) ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ σ ∈ Icc (characterPerronLeftEdge n) 2, ∀ y : ℝ, |y|=t n →
          ‖logDeriv χ.LFunction ((σ : ℂ)+y*I)‖ ≤ C*(Real.log n)^2) ∧
        (∀ y : ℝ, |y| ≤ t n →
          ‖logDeriv χ.LFunction ((characterPerronLeftEdge n : ℂ)+y*I)‖ ≤ C*Real.log n) := by
  obtain ⟨c,A,hc,hA,HA⟩ := exists_symmetric_good_ordinate_sequence
  obtain ⟨t,_,_,Ht⟩ := HA hq hp
  obtain ⟨B,hB,HB⟩ := norm_logDeriv_LFunction_half_integer
  let C := 9*A+3*B
  have hC₁ : 9*A ≤ C := by dsimp [C]; linarith
  have hC₂ : 3*B ≤ C := by dsimp [C]; linarith
  have hloc (n : ℕ) : (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1 := by
    obtain ⟨hl,hr⟩ := (Ht n).1
    constructor <;> linarith
  refine ⟨t,C,by dsimp [C]; positivity,hloc,?_,?_⟩
  · intro n z hz he
    have h₀ : 0 ≤ c/(1+Real.log ((q:ℝ)*((n:ℝ)+3))) := by
      have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq₁ (show 1≤(n:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) n]))
      positivity
    exact (Ht n).2.1 z (by simpa [he] using h₀) ((mem_criticalStripZeroFinset χ).mp hz).2.2.2.2
  · filter_upwards [eventually_ge_atTop (max 4 q)] with n hn
    have h4 := (le_max_left 4 q).trans hn
    have hqn := (le_max_right 4 q).trans hn
    have hnr : (4 : ℝ) ≤ n := by exact_mod_cast h4
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hα : characterPerronLeftEdge n ≤ 2 := by dsimp [characterPerronLeftEdge]; linarith
    constructor
    · intro σ hs y hy
      have h₁ := (Ht n).2.2 ((σ : ℂ)+y*I) (by simpa using hy)
      have h₂ := rectangle_log_bound h4 hqn hs (hy.le.trans (hloc n).2)
      have h₃ := (conductor_log_bounds hq (norm_nonneg ((σ : ℂ)+y*I))).1
      have hsquare := sq_le_sq₀ (by linarith : 0 ≤ Real.log ((q:ℝ)*(‖(σ:ℂ)+y*I‖+2))) (by positivity : 0 ≤ 3*Real.log n)
      apply h₁.trans
      calc _ ≤ A*(3*Real.log n)^2 := mul_le_mul_of_nonneg_left (hsquare.mpr h₂) hA.le
           _ = (9*A)*(Real.log n)^2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)
    · intro y hy
      have he : ((characterPerronLeftEdge n : ℂ)+y*I).re = -(((2*n : ℕ) : ℝ)+1/2) := by
        simp [characterPerronLeftEdge]
      have h₁ := HB hq hp (2*n) _ he
      have h₂ := rectangle_log_bound h4 hqn (show characterPerronLeftEdge n ∈ Icc (characterPerronLeftEdge n) 2 from
        ⟨le_rfl,hα⟩) (hy.trans (hloc n).2)
      calc _ ≤ B*Real.log ((q : ℝ)*(‖(characterPerronLeftEdge n : ℂ)+y*I‖+2)) := h₁
           _ ≤ B*(3*Real.log n) := mul_le_mul_of_nonneg_left h₂ hB.le
           _ = (3*B)*Real.log n := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hlog

end AnalyticNumberTheory.PrimeDistribution

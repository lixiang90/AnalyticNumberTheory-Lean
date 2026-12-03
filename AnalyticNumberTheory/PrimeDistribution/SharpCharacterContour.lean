import AnalyticNumberTheory.PrimeDistribution.CharacterPerronRectangle
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleBoundaryAdd

/-! # The full contour identity for the ordinary character Perron integrand -/

noncomputable section

open Complex Finset Set MeasureTheory
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

set_option maxHeartbeats 800000 in
/-- Removing the double pole changes none of the full boundary integral.
The ordinary integrand therefore has the same exact finite residue identity. -/
theorem rectangleBoundary_ordinary_characterPerron (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (N : ℕ)
    (havoid : ∀ z ∈ criticalStripZeroFinset χ (-T) T, |z.im| ≠ T) :
    rectangleBoundary (characterPerronIntegrand χ x) ⟨characterPerronLeftEdge N,-T⟩ ⟨2,T⟩ =
      2*Real.pi*I*(-characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ) -
        sharpCharacterZeroSum χ x T + ∑ n ∈ range N,
        -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ))/(-(characterTrivialZeroIndex χ n : ℂ)))) := by
  let a := characterPerronLeftEdge N
  have ha : a < 0 := by dsimp [a,characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  let K (z : ℂ) := (1-(parityExp χ : ℂ))/z^2
  have hbd (z : ℂ) (hz : z ∈ Icc a 2 ×ℂ Icc (-T) T) (he : z.re=a ∨ z.re=2 ∨ z.im= -T ∨ z.im=T) :
      z ≠ 0 ∧ χ.LFunction z ≠ 0 := by
    have h₀ : z ≠ 0 := by
      rintro rfl
      simp only [zero_re,zero_im] at he
      rcases he with h|h|h|h <;> linarith
    refine ⟨h₀,fun h => ?_⟩
    have hmem := (mem_characterRectangleZeros_iff (N:=N) hp hq hT.le).mpr ⟨h,h₀,hz.1.1,hz.1.2,abs_le.mpr hz.2⟩
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := characterRectangleZeros_mem_interior hT havoid hmem
    change a < z.re at h₁
    rcases he with he|he|he|he <;> linarith
  have hsum := rectangleBoundary_add_on_edges (a:=a) (b:=2) (c:=-T) (d:=T) (by linarith) (by linarith)
    (f:=characterPerronIntegrand χ x) (g:=K) (by
      intro z hz he
      obtain ⟨hn₀,hL⟩ := hbd z hz he
      have hA := (differentiable_LFunction_of_ne_one (isPrimitive_ne_one hp hq)).analyticAt z
      have hlog : AnalyticAt ℂ (logDeriv χ.LFunction) z := hA.deriv.div hA hL
      have hw : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ)^s) z :=
        differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      change ContinuousAt (fun s : ℂ => -logDeriv χ.LFunction s*(x : ℂ)^s/s) z
      exact ((hlog.neg.differentiableAt.mul hw).div differentiableAt_id hn₀).continuousAt) (by
      intro z hz he
      exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (hbd z hz he).1))
  have hK : rectangleBoundary K ⟨a,-T⟩ ⟨2,T⟩=0 :=
    rectangleBoundary_characterPerron_doublePole χ ha (by norm_num) (neg_lt_zero.mpr hT) hT
  rw [hK,add_zero] at hsum
  exact hsum.symm.trans (rectangleBoundary_characterPerron hp hq hx hT N havoid)

/-- Both orientations of the horizontal side use the same integral directed to real part two. -/
def characterPerronHorizontal (χ : DirichletCharacter ℂ q) (x : ℝ) (N : ℕ) (y : ℝ) : ℂ :=
  ∫ σ : ℝ in characterPerronLeftEdge N..2, characterPerronIntegrand χ x ((σ : ℂ)+y*I)

/-- The upward integral on the left half-integer line. -/
def characterPerronLeftIntegral (χ : DirichletCharacter ℂ q) (x : ℝ) (N : ℕ) (T : ℝ) : ℂ :=
  ∫ t : ℝ in (-T)..T, characterPerronIntegrand χ x ((characterPerronLeftEdge N : ℂ)+t*I)

/-- Solving the ordinary rectangular identity for the sharp nontrivial-zero sum
isolates the right-line Perron inversion and the other three edges. -/
theorem sharpCharacterZeroSum_eq_contour (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (N : ℕ)
    (havoid : ∀ z ∈ criticalStripZeroFinset χ (-T) T, |z.im| ≠ T) :
    sharpCharacterZeroSum χ x T =
      -characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ) +
      (∑ n ∈ range N,-((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ))/(-(characterTrivialZeroIndex χ n : ℂ)))) -
      (1/(2*Real.pi : ℂ))*(∫ t : ℝ in (-T)..T,characterPerronIntegrand χ x ((2:ℂ)+t*I)) +
      (characterPerronHorizontal χ x N T-characterPerronHorizontal χ x N (-T)+I*characterPerronLeftIntegral χ x N T)/
        (2*Real.pi*I) := by
  have h := rectangleBoundary_ordinary_characterPerron hp hq hx hT N havoid
  change characterPerronHorizontal χ x N (-T)-characterPerronHorizontal χ x N T+
    I*(∫ t : ℝ in (-T)..T,characterPerronIntegrand χ x ((2:ℂ)+t*I))-I*characterPerronLeftIntegral χ x N T =
    (2*Real.pi*I)*(-characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ)-sharpCharacterZeroSum χ x T+_) at h
  generalize (∑ n ∈ range N,-((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ))/(-(characterTrivialZeroIndex χ n : ℂ)))) = V at h ⊢
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ,Complex.I_ne_zero]
  linear_combination h

end AnalyticNumberTheory.PrimeDistribution

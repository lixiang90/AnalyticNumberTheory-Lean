import AnalyticNumberTheory.PrimeDistribution.CharacterRectangleZeros
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronResidues

/-! # The finite sharp Perron contour for a primitive Dirichlet character -/

noncomputable section

open Complex Finset Set
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The symmetric height truncation of the unregularized critical-strip sum mρ x^ρ/ρ. -/
def sharpCharacterZeroSum (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ z ∈ criticalStripZeroFinset χ (-T) T,(analyticOrderNatAt χ.LFunction z : ℂ)*((x : ℂ)^z/z)

/-- The height-truncated primitive explicit formula, including the origin and
the full elementary correction from the strictly negative trivial zeros. -/
def primitiveCharacterExplicitApproximation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ) : ℂ :=
  -sharpCharacterZeroSum χ x T - characterOriginConstant χ -
    (1 - (parityExp χ : ℂ)) * (Real.log x : ℂ) + (characterTrivialZeroTerm χ x : ℂ)

set_option maxHeartbeats 800000 in
/-- The regularized sharp Perron rectangle gives the origin residue, all nontrivial
zeros up to the chosen height, and precisely N strictly negative trivial zeros.
No relationship between the physical cutoff, the height and the depth is required. -/
theorem rectangleBoundary_characterPerron (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (N : ℕ)
    (havoid : ∀ z ∈ criticalStripZeroFinset χ (-T) T, |z.im| ≠ T) :
    rectangleBoundary (regularizedCharacterPerron χ x) ⟨characterPerronLeftEdge N,-T⟩ ⟨2,T⟩ =
      2*Real.pi*I*(-characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ) -
        sharpCharacterZeroSum χ x T + ∑ n ∈ range N,
        -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ))/(-(characterTrivialZeroIndex χ n : ℂ)))) := by
  let Z := characterRectangleZeros χ N T
  let w (z : ℂ) := (x : ℂ)^z/z
  let b := -characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ)
  let r (z : ℂ) := if z=0 then b else -((analyticOrderNatAt χ.LFunction z : ℂ)*w z)
  have hn := isPrimitive_ne_one hp hq
  have ha : characterPerronLeftEdge N < 0 := by
    dsimp [characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hnz {z : ℂ} (hz : z ∈ Z) : z ≠ 0 := ((mem_characterRectangleZeros_iff hp hq hT.le).mp hz).2.1
  have h₀ : (0 : ℂ) ∉ Z := fun hz => hnz hz rfl
  have hsum : ∑ z ∈ insert 0 Z,r z = b-sharpCharacterZeroSum χ x T+
      ∑ n ∈ range N,-w (-(characterTrivialZeroIndex χ n : ℂ)) := by
    rw [sum_insert h₀]
    have he : ∑ z ∈ Z,r z = -(∑ z ∈ Z,(analyticOrderNatAt χ.LFunction z : ℂ)*w z) := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun z hz => ite_eq_right (hnz hz)
    rw [he,show Z=characterRectangleZeros χ N T from rfl,sum_characterRectangleZeros hp hq N T w,
      sum_neg_distrib]
    simp only [r,ite_true,eq_self,sharpCharacterZeroSum,w]
    ring
  change rectangleBoundary _ _ _ = 2*Real.pi*I*(b-sharpCharacterZeroSum χ x T+_)
  rw [←hsum]
  apply rectangleBoundary_eq_sum_simpleResidues (by linarith : characterPerronLeftEdge N < 2)
    (by linarith : -T < T)
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨⟨by simpa using ha,by norm_num⟩,by simpa using neg_lt_zero.mpr hT,by simpa using hT⟩
    · exact characterRectangleZeros_mem_interior hT havoid hz
  · intro z hz hnot
    have hn₀ : z ≠ 0 := fun he => hnot (mem_insert.mpr (.inl he))
    have hL : χ.LFunction z ≠ 0 := fun he => hnot (mem_insert_of_mem
      ((mem_characterRectangleZeros_iff hp hq hT.le).mpr ⟨he,hn₀,hz.1.1,hz.1.2,abs_le.mpr hz.2⟩))
    have hA := (differentiable_LFunction_of_ne_one hn).analyticAt z
    have hlog : AnalyticAt ℂ (logDeriv χ.LFunction) z := hA.deriv.div hA hL
    have hw : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ)^s) z :=
      differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    change DifferentiableAt ℂ (fun s : ℂ => -logDeriv χ.LFunction s*(x : ℂ)^s/s+(1-(parityExp χ : ℂ))/s^2) z
    have hK : DifferentiableAt ℂ (fun s : ℂ => (1-(parityExp χ : ℂ))/s^2) z :=
      (differentiableAt_const _).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hn₀)
    exact ((hlog.neg.differentiableAt.mul hw).div differentiableAt_id hn₀).add hK
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · simpa [r,b] using characterPerron_principalPart_origin hp hq hx
    · simpa [r,w,hnz hz] using characterPerron_principalPart_nonzero hn hx (hnz hz)

end AnalyticNumberTheory.PrimeDistribution

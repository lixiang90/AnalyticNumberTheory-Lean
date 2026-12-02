import AnalyticNumberTheory.DirichletLFunctions.CharacterEulerLogarithm
import AnalyticNumberTheory.DirichletLFunctions.FirstTrivialPole
import AnalyticNumberTheory.DirichletLFunctions.TrivialZeroDerivatives
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.FiniteZeroLogarithm
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-! # A zero-free factor for horizontal character logarithms -/

noncomputable section

open Complex Real Set Finset
open scoped Classical
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- A horizontal neighborhood extending to the right of the first trivial zero
and containing the full segment from −3/2+it to 3+it. -/
def characterLogDomain (t : ℝ) : Set ℂ :=
  {z | -(7/4:ℝ)<z.re} ∩ ({z | t-1<z.im} ∩ {z | z.im<t+1})

/-- The first trivial zero and the distinct nontrivial zeros in a closed unit window. -/
def characterLogWindow (χ : DirichletCharacter ℂ q) (t : ℝ) : Finset ℂ :=
  insert (-(parityExp χ:ℂ)) (criticalStripZeroFinset χ (t-1) (t+1))

/-- These factors are all actual zeros and they contain every zero of the ordinary
primitive L-function anywhere in the indicated horizontal domain. -/
theorem characterLogWindow_zeros (hp : χ.IsPrimitive) (hq : 2≤q) (t : ℝ) :
    (∀ p ∈ characterLogWindow χ t, χ.LFunction p=0) ∧
      ∀ s ∈ characterLogDomain t, χ.LFunction s=0 → s ∈ characterLogWindow χ t := by
  constructor
  · intro p h
    rcases mem_insert.mp h with h|h
    · apply (isPrimitive_LFunction_eq_zero_iff hp hq p).mpr
      exact .inl ⟨0,by simpa using h⟩
    · exact ((mem_criticalStripZeroFinset χ).mp h).2.2.2.2
  · intro s hs hz
    obtain ⟨hsr,hsi,hsj⟩ := hs
    rcases (isPrimitive_LFunction_eq_zero_iff hp hq s).mp hz with ⟨n,hn⟩|hz'
    · have hn₀ : n=0 := by
        by_contra h
        have h₁ : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        have he := congrArg Complex.re hn
        norm_num [mul_re] at he
        change -(7/4:ℝ)<s.re at hsr
        linarith [Nat.cast_nonneg (α:=ℝ) (parityExp χ)]
      apply mem_insert.mpr; exact .inl (by simpa [hn₀] using hn)
    · exact mem_insert_of_mem ((mem_criticalStripZeroFinset χ).mpr
        ⟨hz'.1,hz'.2.1,le_of_lt hsi,le_of_lt hsj,hz⟩)

/-- Summation over the logarithmic factors splits into the first trivial zero
of multiplicity one and the intrinsic multiplicity-weighted nontrivial window. -/
theorem sum_characterLogWindow (hp : χ.IsPrimitive) (hq : 2≤q) (t : ℝ) (F : ℂ→ℂ) :
    (∑ z ∈ characterLogWindow χ t, (analyticOrderNatAt χ.LFunction z:ℂ)*F z) =
      F (-(parityExp χ:ℂ))+∑ ρ ∈ characterZeroWindow χ t 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*F ρ := by
  let Z := criticalStripZeroFinset χ (t-1) (t+1)
  have hne : -(parityExp χ:ℂ) ∉ Z := by
    intro h
    have hr := ((mem_criticalStripZeroFinset χ).mp h).1
    simp at hr
    exact (Nat.cast_nonneg (α:=ℝ) (parityExp χ)).not_gt hr
  have hm : analyticOrderNatAt χ.LFunction (-(parityExp χ:ℂ))=1 := by
    have h := congrArg ENat.toNat (analyticOrderAt_LFunction_trivial_zero hp hq 0)
    simpa [analyticOrderNatAt] using h
  rw [characterLogWindow,sum_insert hne,hm,Nat.cast_one,one_mul]
  congr 1
  symm
  apply Finset.sum_preimage (Subtype.val : CriticalStripZerosL χ→ℂ) Z Subtype.val_injective.injOn
    (fun z => (analyticOrderNatAt χ.LFunction z:ℂ)*F z)
  intro z hz he
  obtain ⟨h₁,h₂,_,_,h₃⟩ := (mem_criticalStripZeroFinset χ).mp hz
  exact (he ⟨⟨z,h₁,h₂,h₃⟩,rfl⟩).elim

/-- The principal logarithms of the explicit trivial factor and of the finite
window of nontrivial factors, with the value on the upper lip of each cut. -/
def characterPrincipalZeroLogs (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  Complex.log (s+(parityExp χ:ℂ))+
    ∑ ρ ∈ characterZeroWindow χ t 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*Complex.log (s-(ρ:ℂ))

/-- The Euler-normalized remainder is holomorphic across all the zeros in its
horizontal domain. Its derivative subtracts the first trivial pole and the nontrivial poles. -/
theorem exists_characterLogRemainder (hp : χ.IsPrimitive) (hq : 2≤q) (t : ℝ) :
    let a : ℂ := 3+(t:ℂ)*I
    ∃ g : ℂ→ℂ, DifferentiableOn ℂ g (characterLogDomain t) ∧
      g a=characterEulerLog χ a-characterPrincipalZeroLogs χ t a ∧
      (∀ s ∈ characterLogDomain t, χ.LFunction s=
        (∏ p ∈ characterLogWindow χ t, (s-p)^(analyticOrderNatAt χ.LFunction p))*Complex.exp (g s)) ∧
      ∀ s ∈ characterLogDomain t, χ.LFunction s≠0 → deriv g s=logDeriv χ.LFunction s-(s+(parityExp χ:ℂ))⁻¹-
        ∑ ρ ∈ characterZeroWindow χ t 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹ := by
  intro a
  have ha : a∈characterLogDomain t := by
    change -(7/4:ℝ)<a.re ∧ t-1<a.im ∧ a.im<t+1
    norm_num [a]
  have ho : IsOpen (characterLogDomain t) := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hc := (convex_halfSpace_re_gt (-(7/4:ℝ))).inter
    ((convex_halfSpace_im_gt (t-1)).inter (convex_halfSpace_im_lt (t+1)))
  let : ContractibleSpace (characterLogDomain t) := hc.contractibleSpace ⟨a,ha⟩
  have hsc : IsSimplyConnected (characterLogDomain t) := inferInstanceAs (SimplyConnectedSpace (characterLogDomain t))
  obtain ⟨hZ,hcover⟩ := characterLogWindow_zeros hp hq t
  obtain ⟨g,hg,hga,H,hd⟩ := exists_normalized_logarithmic_remainder ho hsc (characterLogWindow χ t)
    (DirichletCharacter.differentiable_LFunction (isPrimitive_ne_one hp hq)) hZ hcover ha
    (exp_characterEulerLog χ (s:=a) (by simp [a]))
  refine ⟨g,hg,?_,H,?_⟩
  · rw [hga,sum_characterLogWindow hp hq t (fun p => Complex.log (a-p))]
    simp only [sub_neg_eq_add,characterPrincipalZeroLogs]
  · intro s hs hr
    rw [hd s hs hr,sum_characterLogWindow hp hq t (fun p => (s-p)⁻¹)]
    simp only [sub_neg_eq_add]; abel

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.CharacterAbscissae
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # The Dirichlet beta function as an ordered series on the odd integers -/

noncomputable section
open Complex Filter AnalyticNumberTheory.DirichletLFunctions
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

/-- The odd quadratic character of modulus four with complex values. -/
def betaCharacter : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Evaluating the character on a natural number commutes with casting the integer value. -/
theorem betaCharacter_apply (n : ℕ) : betaCharacter n = (ZMod.χ₄ n : ℂ) := rfl

/-- The character vanishes at the even indices. -/
theorem betaCharacter_even (m : ℕ) : betaCharacter (↑(2*m : ℕ)) = 0 := by
  rw [betaCharacter_apply,ZMod.χ₄_nat_eq_if_mod_four,ite_eq_left (by omega),Int.cast_zero]

/-- On successive odd indices the signs alternate, starting with one. -/
theorem betaCharacter_odd (m : ℕ) : betaCharacter (↑(2*m+1 : ℕ)) = (-1 : ℂ)^m := by
  rw [betaCharacter_apply,ZMod.χ₄_eq_neg_one_pow (by omega),
    show (2*m+1)/2=m by omega,Int.cast_pow,Int.cast_neg,Int.cast_one]

/-- The value at three distinguishes this character from the principal character. -/
theorem betaCharacter_ne_one : betaCharacter ≠ 1 := by
  intro h
  have he := betaCharacter_odd 1
  have hu : IsUnit (↑(2*1+1 : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
  rw [h,MulChar.one_apply hu] at he
  norm_num at he

/-- The Dirichlet beta function, with its continuation given by the character L-function. -/
def dirichletBeta (s : ℂ) : ℂ := betaCharacter.LFunction s

/-- The first N odd terms of the alternating expansion of the beta function. -/
def betaPartialSum (s : ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.range N, (-1 : ℂ)^m / (↑(2*m+1 : ℕ) : ℂ)^s

/-- The even cutoff of the character series keeps precisely N odd terms. -/
theorem dirichletPartialSum_beta_even (s : ℂ) (N : ℕ) :
    dirichletPartialSum (fun n : ℕ => betaCharacter n) s (2*N) = betaPartialSum s N := by
  induction N with
  | zero => simp [dirichletPartialSum,betaPartialSum]
  | succ n ih =>
    rw [Nat.mul_succ,dirichletPartialSum_succ,dirichletPartialSum_succ,ih,
      LSeries.term_of_ne_zero (by omega : 2*n+1 ≠ 0),
      LSeries.term_of_ne_zero (by omega : 2*n+1+1 ≠ 0),betaCharacter_odd,
      show 2*n+1+1=2*(n+1) by omega,betaCharacter_even,zero_div,add_zero,
      betaPartialSum,betaPartialSum,Finset.sum_range_succ]

/-- Exact reindexing at any cutoff, including an odd final term. -/
theorem dirichletPartialSum_beta (s : ℂ) (N : ℕ) :
    dirichletPartialSum (fun n : ℕ => betaCharacter n) s N = betaPartialSum s ((N+1)/2) := by
  rw [← dirichletPartialSum_beta_even]
  by_cases h : N % 2 = 0
  · rw [show 2*((N+1)/2)=N by omega]
  · rw [show 2*((N+1)/2)=N+1 by omega,dirichletPartialSum_succ,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero N),show N.succ=2*((N+1)/2) by omega,
      betaCharacter_even,zero_div,add_zero]

/-- The odd alternating partial sums tend to the continued beta function
throughout the open right half-plane, including the conditional strip. -/
theorem tendsto_betaPartialSum {s : ℂ} (hs : 0 < s.re) :
    Tendsto (betaPartialSum s) atTop (𝓝 (dirichletBeta s)) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  simpa only [Function.comp_def,dirichletPartialSum_beta_even,dirichletBeta] using
    (tendsto_dirichletPartialSum_LFunction betaCharacter_ne_one hs).comp ht

/-- The alternating beta expansion converges in its natural order exactly
when the real part is positive. -/
theorem betaPartialSum_converges_iff (s : ℂ) :
    (∃ c : ℂ, Tendsto (betaPartialSum s) atTop (𝓝 c)) ↔ 0 < s.re := by
  refine ⟨fun ⟨c,h⟩ => ?_,fun hs => ⟨_,tendsto_betaPartialSum hs⟩⟩
  apply (dirichletConvergesAt_character_iff betaCharacter_ne_one s).mp
  have ht : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by omega
  exact ⟨c,(h.comp ht).congr (fun n => (dirichletPartialSum_beta s n).symm)⟩

/-- Absolute convergence of the odd expansion begins at Re(s) > 1. -/
theorem summable_beta_iff (s : ℂ) :
    Summable (fun m : ℕ => (-1 : ℂ)^m / (↑(2*m+1 : ℕ) : ℂ)^s) ↔ 1 < s.re := by
  have hinj : Function.Injective (fun m : ℕ => 2*m+1) := by
    intro m n h
    dsimp only at h
    omega
  rw [← DirichletCharacter.LSeriesSummable_iff (NeZero.ne 4) betaCharacter,LSeriesSummable,
    ← hinj.summable_iff (f := LSeries.term (fun n : ℕ => betaCharacter n) s)]
  · refine summable_congr fun m => ?_
    rw [Function.comp_apply,LSeries.term_of_ne_zero (by omega : 2*m+1 ≠ 0),betaCharacter_odd]
  · intro n hn
    have he : n = 2*(n/2) := by
      by_contra h
      exact hn ⟨n/2,by dsimp only; omega⟩
    rw [he]
    simp only [LSeries.term,betaCharacter_even,zero_div,ite_self]

end AnalyticNumberTheory.DirichletSeries

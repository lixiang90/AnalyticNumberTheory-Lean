import AnalyticNumberTheory.DirichletLFunctions.LegendreSineProducts
import AnalyticNumberTheory.ExponentialSums.QuadraticClassPolynomials

/-! # Values at one of the quadratic cyclotomic factors

The two factors at one multiply to p. Their absolute values are the
quadratic sine products, so their quotient of norms is the sine ratio
occurring in the real quadratic L-value.
-/

noncomputable section

open Finset Polynomial
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.AnalyticTools
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

private theorem prod_legendreClass_reps {A : Type*} [CommMonoid A] {ε : ℤ} (hε : ε ≠ 0)
    (f : ZMod p → A) :
    ∏ a ∈ legendreClass p ε, f a =
      ∏ n ∈ (Ico 1 p).filter (fun n : ℕ => quadraticChar (ZMod p) (n : ZMod p) = ε), f (n : ZMod p) := by
  refine prod_bij (fun a _ => a.val) ?_ (fun _ _ _ _ he => ZMod.val_injective p he) ?_ (fun _ _ => by simp)
  · intro a ha
    have h := (mem_filter.mp ha).2
    have ha₀ : a ≠ 0 := quadraticChar_eq_zero_iff.not.mp (h ▸ hε)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ZMod.val_pos.mpr ha₀, a.val_lt⟩, by simpa using h⟩
  · intro n hn
    obtain ⟨hr,he⟩ := mem_filter.mp hn
    exact ⟨(n : ZMod p), mem_filter.mpr ⟨mem_univ _, he⟩, ZMod.val_natCast_of_lt (mem_Ico.mp hr).2⟩

/-- Products on the two field classes agree with products on their positive natural representatives. -/
theorem prod_legendreClasses_eq_reps {A : Type*} [CommMonoid A] (f : ZMod p → A) :
    (∏ a ∈ legendreClass p 1, f a) = (∏ n ∈ quadraticResidueReps p, f (n : ZMod p)) ∧
    (∏ a ∈ legendreClass p (-1), f a) = ∏ n ∈ quadraticNonresidueReps p, f (n : ZMod p) := by
  constructor
  · rw [prod_legendreClass_reps one_ne_zero, quadraticResidueReps]
    congr 1
    ext n
    simp only [mem_filter]
    apply and_congr_right
    intro hn
    have h := mem_Ico.mp hn
    have hn₀ := (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 h.2)
    exact quadraticChar_one_iff_isSquare hn₀
  · rw [prod_legendreClass_reps (by norm_num : (-1 : ℤ) ≠ 0), quadraticNonresidueReps]
    congr 1
    ext n
    simp only [mem_filter, quadraticChar_neg_one_iff_not_isSquare]

/-- Substituting one produces the product of the corresponding complex chords. -/
theorem eval_one_quadraticClassPolynomial (ε : ℤ) :
    (quadraticClassPolynomial p ε).eval 1 = ∏ a ∈ legendreClass p ε, (1-ZMod.stdAddChar a) := by
  simp only [quadraticClassPolynomial, eval_prod, eval_sub, eval_X, eval_C]

/-- The two complex class factors at one have product p. -/
theorem eval_one_quadraticClassPolynomial_mul (p : ℕ) [Fact p.Prime] :
    (quadraticClassPolynomial p 1).eval 1 * (quadraticClassPolynomial p (-1)).eval 1 = (p : ℂ) := by
  obtain ⟨hR,hN⟩ := prod_legendreClasses_eq_reps (p := p) (fun a => 1-ZMod.stdAddChar a)
  rw [eval_one_quadraticClassPolynomial, eval_one_quadraticClassPolynomial, hR, hN]
  rw [quadraticResidueReps, quadraticNonresidueReps, prod_filter_mul_prod_filter_not, prod_one_sub_stdAddChar]

/-- The sine ratio is the ratio of the absolute values of the two class polynomials at one. -/
theorem legendreSineRatio_eq_norm_classPolynomials (hp : p ≠ 2) :
    legendreSineRatio p = ‖(quadraticClassPolynomial p (-1)).eval 1‖ /
      ‖(quadraticClassPolynomial p 1).eval 1‖ := by
  obtain ⟨hR,hN⟩ := prod_legendreClasses_eq_reps (p := p) (fun a => ‖1-ZMod.stdAddChar a‖)
  rw [eval_one_quadraticClassPolynomial, eval_one_quadraticClassPolynomial, norm_prod, norm_prod, hN, hR]
  have hc (t : Finset ℕ) (ht : t ⊆ Ico 1 p) :
      (∏ n ∈ t, ‖1-ZMod.stdAddChar (n : ZMod p)‖) =
        2^t.card * ∏ n ∈ t, Real.sin (Real.pi*n/p) := by
    calc
      _ = ∏ n ∈ t, 2*Real.sin (Real.pi*n/p) :=
        prod_congr rfl fun _ hn => norm_one_sub_stdAddChar_nat (ht hn)
      _ = _ := by rw [prod_mul_distrib, prod_const]
  have hnsub : quadraticNonresidueReps p ⊆ Ico 1 p := by
    intro n hn
    simp only [quadraticNonresidueReps, mem_filter] at hn
    exact hn.1
  have hrsub : quadraticResidueReps p ⊆ Ico 1 p := by
    intro n hn
    simp only [quadraticResidueReps, mem_filter] at hn
    exact hn.1
  rw [hc _ hnsub, hc _ hrsub,
    card_quadraticResidueReps_eq_nonresidues hp]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).symm

/-- For primes 1 modulo 4 the nonsquare factor at one has strictly larger modulus than the square factor. -/
theorem norm_eval_one_residue_lt_nonresidue (hp : p % 4 = 1) :
    ‖(quadraticClassPolynomial p 1).eval 1‖ < ‖(quadraticClassPolynomial p (-1)).eval 1‖ := by
  have h := one_lt_legendreSineRatio hp
  rw [legendreSineRatio_eq_norm_classPolynomials (by omega : p ≠ 2)] at h
  have hn : (quadraticClassPolynomial p 1).eval 1 ≠ 0 := by
    intro hz
    have he := eval_one_quadraticClassPolynomial_mul p
    rw [hz, zero_mul] at he
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he.symm
  exact (one_lt_div (norm_pos_iff.mpr hn)).mp h

end AnalyticNumberTheory.DirichletLFunctions

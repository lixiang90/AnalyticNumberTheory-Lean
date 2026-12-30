import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization

/-! # The least genus for a sequence of prescribed zeros -/

noncomputable section
open Filter Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- Least natural number p for which the inverse powers of exponent p+1 are summable.
Use this value under a finite-convergence-exponent hypothesis. -/
def canonicalGenus (a : ℕ → ℂ) : ℕ :=
  sInf {p : ℕ | Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))}

variable {a : ℕ → ℂ} {p : ℕ}

/-- Any convergent integral test exponent gives an upper bound for the least genus. -/
theorem canonicalGenus_le (h : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))) :
    canonicalGenus a ≤ p :=
  Nat.sInf_le (s := {k : ℕ | Summable (fun n => ‖a n‖ ^ (-((k+1:ℕ):ℝ)))}) h

/-- The series at the successor of the least genus converges. -/
theorem summable_canonicalGenus (ha : ∀ n, a n ≠ 0) (hf : HasFiniteConvergenceExponent a) :
    Summable (fun n => ‖a n‖ ^ (-((canonicalGenus a+1:ℕ):ℝ))) := by
  have h : convergenceExponent a < ((Nat.floor (convergenceExponent a) + 1 : ℕ):ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  exact Nat.sInf_mem (s := {k : ℕ | Summable (fun n => ‖a n‖ ^ (-((k+1:ℕ):ℝ)))})
    ⟨_,summable_norm_rpow_neg_of_convergenceExponent_lt ha hf h⟩

/-- The admissible genera are exactly the integers at or above the least genus. -/
theorem canonicalGenus_le_iff (ha : ∀ n, a n ≠ 0) (hf : HasFiniteConvergenceExponent a) :
    canonicalGenus a ≤ p ↔ Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ))) := by
  refine ⟨fun hp => ?_,canonicalGenus_le⟩
  exact summable_norm_rpow_neg_of_le ha (by positivity) (by exact_mod_cast Nat.succ_le_succ hp)
    (summable_canonicalGenus ha hf)

/-- The convergence exponent lies in the closed unit interval from the genus
to its successor. Both endpoints can occur. -/
theorem convergenceExponent_mem_genus_Icc (ha : ∀ n, a n ≠ 0)
    (hf : HasFiniteConvergenceExponent a) :
    convergenceExponent a ∈ Icc (canonicalGenus a : ℝ) ((canonicalGenus a:ℝ)+1) := by
  constructor
  · by_contra! h
    cases he : canonicalGenus a with
    | zero =>
      rw [he,Nat.cast_zero] at h
      exact (convergenceExponent_nonneg a).not_gt h
    | succ k =>
      rw [he] at h
      have hm : canonicalGenus a ≤ k :=
        canonicalGenus_le (summable_norm_rpow_neg_of_convergenceExponent_lt ha hf h)
      omega
  · simpa using convergenceExponent_le (by positivity) (summable_canonicalGenus ha hf)

/-- Away from the upper endpoint the genus is the integer part of the exponent. -/
theorem canonicalGenus_eq_floor_of_lt (ha : ∀ n, a n ≠ 0) (hf : HasFiniteConvergenceExponent a)
    (h : convergenceExponent a < (canonicalGenus a:ℝ)+1) :
    canonicalGenus a = Nat.floor (convergenceExponent a) :=
  ((Nat.floor_eq_iff (convergenceExponent_nonneg _)).mpr
    ⟨(convergenceExponent_mem_genus_Icc ha hf).1,h⟩).symm

/-- A nonintegral exponent always has genus equal to its integer part. -/
theorem canonicalGenus_eq_floor_of_nonintegral (ha : ∀ n, a n ≠ 0)
    (hf : HasFiniteConvergenceExponent a) (h : ∀ m : ℕ, convergenceExponent a ≠ (m:ℝ)) :
    canonicalGenus a = Nat.floor (convergenceExponent a) := by
  apply canonicalGenus_eq_floor_of_lt ha hf
  refine (convergenceExponent_mem_genus_Icc ha hf).2.lt_of_ne ?_
  simpa using h (canonicalGenus a + 1)

/-- Convergence exponent zero forces genus zero. -/
theorem canonicalGenus_eq_zero (ha : ∀ n, a n ≠ 0) (hf : HasFiniteConvergenceExponent a)
    (h : convergenceExponent a = 0) : canonicalGenus a = 0 := by
  have h' := (convergenceExponent_mem_genus_Icc ha hf).1
  rw [h] at h'
  simpa using h'

/-- At a positive integer exponent k+1, genus k occurs precisely when the
critical series converges. Otherwise the genus is k+1. -/
theorem canonicalGenus_at_integer (ha : ∀ n, a n ≠ 0) (hf : HasFiniteConvergenceExponent a)
    (k : ℕ) (h : convergenceExponent a = ((k+1:ℕ):ℝ)) :
    (canonicalGenus a = k ↔ Summable (fun n => ‖a n‖ ^ (-((k+1:ℕ):ℝ)))) ∧
    (canonicalGenus a = k+1 ↔ ¬ Summable (fun n => ‖a n‖ ^ (-((k+1:ℕ):ℝ)))) := by
  have hh := convergenceExponent_mem_genus_Icc ha hf
  rw [mem_Icc,h] at hh
  push_cast at hh
  have hl : k ≤ canonicalGenus a := by exact_mod_cast le_of_add_le_add_right hh.2
  have hu : canonicalGenus a ≤ k+1 := by exact_mod_cast hh.1
  rw [← canonicalGenus_le_iff ha hf]
  omega

/-- The exponent hypothesis implies local finiteness, without requiring that the
sequence be listed in order of increasing modulus. -/
theorem finite_norm_le_of_convergenceExponent (ha : ∀ n, a n ≠ 0)
    (hf : HasFiniteConvergenceExponent a) (R : ℝ) : {n : ℕ | ‖a n‖ ≤ R}.Finite := by
  obtain ⟨σ,hσ,hs⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_norm_atTop_of_summable ha hσ hs).eventually
    (eventually_gt_atTop R))
  exact (finite_Iio N).subset (fun n hn => lt_of_not_ge (fun h => (hN n h).not_ge hn))

/-- The canonical product formed with the least genus has exact order equal
to the convergence exponent, including the convergent integer endpoint. -/
theorem exactOrder_canonicalProduct_minimal (ha : ∀ n, a n ≠ 0)
    (hf : HasFiniteConvergenceExponent a) :
    exactOrder (canonicalProduct a (canonicalGenus a)) = convergenceExponent a :=
  exactOrder_canonicalProduct_eq_convergenceExponent ha
    (finite_norm_le_of_convergenceExponent ha hf) (summable_canonicalGenus ha hf)
    (convergenceExponent_mem_genus_Icc ha hf).1

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

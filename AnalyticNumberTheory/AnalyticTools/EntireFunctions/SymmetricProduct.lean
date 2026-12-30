import AnalyticNumberTheory.AnalyticTools.EntireFunctions.Order

/-! # Pairing symmetric zeros in a canonical product -/

noncomputable section
open Complex Finset
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

private theorem pair_exponents (p : ℕ) (z : ℂ) :
    (∑ k ∈ Icc 1 p, z ^ k / (k:ℂ)) + (∑ k ∈ Icc 1 p, (-z) ^ k / (k:ℂ)) =
      ∑ j ∈ Icc 1 (p/2), (z^2) ^ j / (j:ℂ) := by
  let f (k : ℕ) := z ^ k / (k:ℂ) + (-z) ^ k / (k:ℂ)
  let S := (Icc 1 (p/2)).image (fun j : ℕ => 2*j)
  have hs : S ⊆ Icc 1 p := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    rw [mem_Icc] at *
    omega
  have hz : ∀ k ∈ Icc 1 p, k ∉ S → f k = 0 := by
    intro k hk h
    have ho : Odd k := by
      refine ⟨k/2,?_⟩
      by_contra h'
      apply h
      rw [mem_Icc] at hk
      exact mem_image.mpr ⟨k/2,mem_Icc.mpr (by omega),by omega⟩
    simp [f,ho.neg_pow,neg_div]
  rw [← sum_add_distrib]
  change ∑ k ∈ Icc 1 p, f k = _
  rw [← sum_subset hs hz]
  unfold S
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  apply sum_congr rfl
  intro j hj
  have hj' : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [mem_Icc] at hj; omega)
  simp only [f, pow_mul, neg_sq, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- A pair of opposite primary factors descends under squaring, halving
the genus with integer division. -/
theorem weierstrassPrimaryFactor_mul_neg (p : ℕ) (z : ℂ) :
    weierstrassPrimaryFactor p z * weierstrassPrimaryFactor p (-z) =
      weierstrassPrimaryFactor (p/2) (z^2) := by
  unfold weierstrassPrimaryFactor
  rw [mul_mul_mul_comm, ← exp_add, pair_exponents, sub_neg_eq_add,
    mul_comm (1-z), ← sq_sub_sq, one_pow]

variable {a : ℕ → ℂ} {p : ℕ}

/-- For any admissible genus, pairing gives a convergent product over squared zeros.
No ordering assumption or nonvanishing condition on the evaluation point is needed. -/
theorem hasProd_paired_canonicalProduct (ha : ∀ n, a n ≠ 0)
    (hs : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))) (z : ℂ) :
    HasProd (fun n => weierstrassPrimaryFactor (p/2) (z^2 / (a n)^2))
      (canonicalProduct a p z * canonicalProduct a p (-z)) := by
  have he : (fun n => weierstrassPrimaryFactor (p/2) (z^2 / (a n)^2)) =
      fun n => weierstrassPrimaryFactor p (z / a n) * weierstrassPrimaryFactor p (-z / a n) := by
    funext n
    rw [neg_div, weierstrassPrimaryFactor_mul_neg, div_pow]
  rw [he]
  exact (multipliable_canonicalProduct ha hs z).hasProd.mul
    (multipliable_canonicalProduct ha hs (-z)).hasProd

/-- The even product g(z)g(-z) is a canonical product evaluated at z². -/
theorem canonicalProduct_mul_neg (ha : ∀ n, a n ≠ 0)
    (hs : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ)))) (z : ℂ) :
    canonicalProduct a p z * canonicalProduct a p (-z) =
      canonicalProduct (fun n => (a n)^2) (p/2) (z^2) :=
  (hasProd_paired_canonicalProduct ha hs z).tprod_eq.symm

/-- Genus one gives the familiar quadratic factors 1 − z²/a². -/
theorem hasProd_quadraticFactors (ha : ∀ n, a n ≠ 0)
    (hs : Summable (fun n => ‖a n‖ ^ (-((2:ℕ):ℝ)))) (z : ℂ) :
    HasProd (fun n => 1 - z^2 / (a n)^2)
      (canonicalProduct a 1 z * canonicalProduct a 1 (-z)) := by
  simpa only [show 1 / 2 = (0:ℕ) by decide, weierstrassPrimaryFactor_zero] using
    hasProd_paired_canonicalProduct (p := 1) ha hs z

/-- When consecutive zeros are opposite, the canonical product of the full list
is the lower-genus product over the squares of the even-indexed entries. -/
theorem canonicalProduct_of_opposite_pairs (ha : ∀ n, a n ≠ 0)
    (hs : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ))))
    (hop : ∀ n, a (2*n+1) = -a (2*n)) (z : ℂ) :
    canonicalProduct a p z = canonicalProduct (fun n => (a (2*n))^2) (p/2) (z^2) := by
  have hs' : Summable (fun n : ℕ => ‖a (2*n)‖ ^ (-((p+1:ℕ):ℝ))) :=
    hs.comp_injective (i := fun n => 2*n) (by intro i j h; dsimp at h; omega)
  let f (n : ℕ) := weierstrassPrimaryFactor p (z / a n)
  have he : Multipliable (fun n => f (2*n)) :=
    multipliable_canonicalProduct (fun n => ha (2*n)) hs' z
  have ho : (fun n => f (2*n+1)) = fun n => weierstrassPrimaryFactor p (-z / a (2*n)) := by
    funext n
    simp only [f,hop,div_neg,neg_div]
  have hm : Multipliable (fun n => f (2*n+1)) := by
    rw [ho]
    exact multipliable_canonicalProduct (fun n => ha (2*n)) hs' (-z)
  change ∏' n, f n = _
  rw [← tprod_even_mul_odd he hm, ho]
  exact canonicalProduct_mul_neg (fun n => ha (2*n)) hs' z

/-- Pairing opposite zeros makes the full product even. -/
theorem canonicalProduct_even_of_opposite_pairs (ha : ∀ n, a n ≠ 0)
    (hs : Summable (fun n => ‖a n‖ ^ (-((p+1:ℕ):ℝ))))
    (hop : ∀ n, a (2*n+1) = -a (2*n)) (z : ℂ) :
    canonicalProduct a p (-z) = canonicalProduct a p z := by
  rw [canonicalProduct_of_opposite_pairs ha hs hop,
    canonicalProduct_of_opposite_pairs ha hs hop z, neg_sq]

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

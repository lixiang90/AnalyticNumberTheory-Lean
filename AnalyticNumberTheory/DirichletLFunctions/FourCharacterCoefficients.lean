import AnalyticNumberTheory.DirichletLFunctions.Characters
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Convolution

/-! # Nonnegative Dirichlet coefficients of the four-character product -/

noncomputable section
open Complex Real
open scoped Nat ArithmeticFunction LSeries

namespace AnalyticNumberTheory.DirichletLFunctions

private noncomputable def realCharArith {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (ψ n).re, by simp⟩

private lemma realCharArith_isMultiplicative {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) : (realCharArith ψ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [realCharArith]
  · intro m n _
    rcases eq_or_ne m 0 with rfl | hm
    · simp [realCharArith]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [realCharArith]
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    simp only [realCharArith, ArithmeticFunction.coe_mk, hmn, hm, hn, ↓reduceIte,
      Nat.cast_mul, map_mul]
    rw [Complex.mul_re, hr (m : ZMod q), hr (n : ZMod q), mul_zero, sub_zero]

private lemma realCharArith_prime_pow {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    realCharArith ψ (p ^ k) = (ψ p).re ^ k := by
  induction k with
  | zero => simp [realCharArith]
  | succ k ih =>
      have hpk1 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp
      have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp
      have ih' : (ψ ((p ^ k : ℕ) : ZMod q)).re = (ψ p).re ^ k := by
        simpa only [realCharArith, ArithmeticFunction.coe_mk, hpk, ↓reduceIte] using ih
      simp only [realCharArith, ArithmeticFunction.coe_mk, hpk1, ↓reduceIte]
      rw [pow_succ, Nat.cast_mul, map_mul, Complex.mul_re, hr ((p ^ k : ℕ) : ZMod q),
        hr (p : ZMod q), mul_zero, sub_zero, ih', ← pow_succ]

private lemma realCharArith_quad_val {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) (p : ℕ) :
    (ψ p).re = 0 ∨ (ψ p).re = 1 ∨ (ψ p).re = -1 := by
  have hsq : ψ ^ 2 = 1 := (isReal_iff_sq_eq_one ψ).mp hr
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq p with h | h | h
  · left; simpa using congrArg Complex.re h
  · right; left; simpa using congrArg Complex.re h
  · right; right; simpa using congrArg Complex.re h

private lemma arith_mul_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos]

private lemma geom_neg_one_sum_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i = if Even n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hn : Even n
      · have hodd : Odd (n + 1) := hn.add_one
        have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
        simp [hn, hnot, hodd.neg_one_pow]
      · have hev : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
        simp [hn, hev, hev.neg_one_pow]

private lemma geom_neg_one_sum_nonneg (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i := by
  rw [geom_neg_one_sum_eq]
  split_ifs <;> norm_num

private lemma mul_geom_neg_one_sum_nonneg (y : ℝ) (n : ℕ) :
    0 ≤ y ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i := by
  rw [geom_neg_one_sum_eq]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [mul_one, ← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg y) m
  · simp

private lemma geom_quad_sum_nonneg {y : ℝ} (hy : y = 0 ∨ y = 1 ∨ y = -1) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), y ^ i := by
  rcases hy with rfl | rfl | rfl
  · exact Finset.sum_nonneg fun i _ ↦ pow_nonneg le_rfl i
  · exact Finset.sum_nonneg fun i _ ↦ pow_nonneg zero_le_one i
  · exact geom_neg_one_sum_nonneg n

variable {q₁ q₂ q₃ : ℕ}

private def fourFoldMulR (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (η : DirichletCharacter ℂ q₃) :
    ArithmeticFunction ℝ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) *
    (realCharArith ψ₂ * realCharArith η)

private lemma fourFoldMulR_isMultiplicative
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η) :
    (fourFoldMulR ψ₁ ψ₂ η).IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (realCharArith_isMultiplicative hr₁)).mul
    ((realCharArith_isMultiplicative hr₂).mul
      (realCharArith_isMultiplicative hrη))

private lemma fourFoldMulR_prime_pow_nonneg
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η)
    (hmul : ∀ n : ℕ, η n=ψ₁ n*ψ₂ n) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ fourFoldMulR ψ₁ ψ₂ η (p ^ k) := by
  have hx := realCharArith_quad_val hr₁ p
  have hy := realCharArith_quad_val hr₂ p
  have hprod_re : (η p).re = (ψ₁ p).re * (ψ₂ p).re := by
    rw [hmul p,Complex.mul_re,hr₂ (p : ZMod q₂),mul_zero,sub_zero]
  have hz_pk : ∀ t : ℕ, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) = 1 :=
    fun t ↦ by
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        pow_ne_zero t hp.ne_zero, ↓reduceIte, Nat.cast_one]
  have h1_pk : ∀ t : ℕ, realCharArith ψ₁ (p ^ t) = (ψ₁ p).re ^ t :=
    fun t ↦ realCharArith_prime_pow hr₁ hp.ne_zero t
  have h2_pk : ∀ t : ℕ, realCharArith ψ₂ (p ^ t) = (ψ₂ p).re ^ t :=
    fun t ↦ realCharArith_prime_pow hr₂ hp.ne_zero t
  have h12_pk : ∀ t : ℕ, realCharArith η (p ^ t) = ((ψ₁ p).re * (ψ₂ p).re) ^ t :=
    fun t ↦ by rw [realCharArith_prime_pow hrη hp.ne_zero t, hprod_re]
  rcases hx with hx0 | hx1 | hxm1
  · dsimp only [fourFoldMulR]
    rw [arith_mul_prime_pow _ _ hp k]
    have hA_eq : ∀ i : ℕ,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) (p ^ i) = 1 := by
      intro i
      rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₁ (p ^ (i - t)) = (0 : ℝ) ^ (i - t) := by
        intro t _
        rw [hz_pk t, h1_pk (i - t), hx0, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single i]
      · simp
      · intro t ht hti
        have hlt : 0 < i - t := by
          have := Finset.mem_range.mp ht
          omega
        exact zero_pow hlt.ne'
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    have hB_eq : ∀ j : ℕ,
        (realCharArith ψ₂ * realCharArith η) (p ^ j) = (ψ₂ p).re ^ j := by
      intro j
      rw [arith_mul_prime_pow _ _ hp j]
      have hterm : ∀ b ∈ Finset.range (j + 1),
          realCharArith ψ₂ (p ^ b) * realCharArith η (p ^ (j - b)) =
            (ψ₂ p).re ^ b * (0 : ℝ) ^ (j - b) := by
        intro b _
        rw [h2_pk b, h12_pk (j - b), hx0, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j]
      · simp
      · intro b hb hbj
        have hlt : 0 < j - b := by
          have := Finset.mem_range.mp hb
          omega
        simp [zero_pow hlt.ne']
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    have hsum_eq : ∑ i ∈ Finset.range (k + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) (p ^ i) *
          (realCharArith ψ₂ * realCharArith η) (p ^ (k - i)) =
        ∑ i ∈ Finset.range (k + 1), (ψ₂ p).re ^ (k - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA_eq i, hB_eq (k - i), one_mul]
    rw [hsum_eq]
    have hrefl := Finset.sum_range_reflect (fun i ↦ (ψ₂ p).re ^ i) (k + 1)
    simp only [Nat.add_sub_cancel_right] at hrefl
    rw [hrefl]
    exact geom_quad_sum_nonneg hy k
  · have hcomm : fourFoldMulR ψ₁ ψ₂ η =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₂) *
          (realCharArith ψ₁ * realCharArith η) := by
      dsimp only [fourFoldMulR]
      ring
    rw [hcomm, arith_mul_prime_pow _ _ hp k]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ ?_
    · rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₂ (p ^ (i - t)) = (ψ₂ p).re ^ (i - t) := by
        intro t _
        rw [hz_pk t, h2_pk (i - t), one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun t ↦ (ψ₂ p).re ^ t) (i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_quad_sum_nonneg hy i
    · rw [arith_mul_prime_pow _ _ hp (k - i)]
      have hterm : ∀ b ∈ Finset.range (k - i + 1),
          realCharArith ψ₁ (p ^ b) * realCharArith η (p ^ (k - i - b)) =
            (ψ₂ p).re ^ (k - i - b) := by
        intro b _
        rw [h1_pk b, h12_pk (k - i - b), hx1, one_pow, one_mul, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun b ↦ (ψ₂ p).re ^ b) (k - i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_quad_sum_nonneg hy (k - i)
  · dsimp only [fourFoldMulR]
    rw [arith_mul_prime_pow _ _ hp k]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ ?_
    · rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₁ (p ^ (i - t)) = (-1 : ℝ) ^ (i - t) := by
        intro t _
        rw [hz_pk t, h1_pk (i - t), hxm1, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun t ↦ (-1 : ℝ) ^ t) (i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_neg_one_sum_nonneg i
    · rw [arith_mul_prime_pow _ _ hp (k - i)]
      have hterm : ∀ b ∈ Finset.range (k - i + 1),
          realCharArith ψ₂ (p ^ b) * realCharArith η (p ^ (k - i - b)) =
            (ψ₂ p).re ^ (k - i) * (-1 : ℝ) ^ (k - i - b) := by
        intro b hb
        have hble : b ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [h2_pk b, h12_pk (k - i - b), hxm1, mul_pow, ← mul_assoc, mul_comm ((ψ₂ p).re ^ b),
          mul_assoc, ← pow_add, show b + (k - i - b) = k - i by omega, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrefl := Finset.sum_range_reflect (fun b ↦ (-1 : ℝ) ^ b) (k - i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact mul_geom_neg_one_sum_nonneg (ψ₂ p).re (k - i)

private lemma fourFoldMulR_nonneg
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η)
    (hmul : ∀ n : ℕ, η n=ψ₁ n*ψ₂ n) (n : ℕ) :
    0 ≤ fourFoldMulR ψ₁ ψ₂ η n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (fourFoldMulR ψ₁ ψ₂ η)
    (fourFoldMulR_isMultiplicative hr₁ hr₂ hrη) hn, Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_nonneg fun p hp ↦
    fourFoldMulR_prime_pow_nonneg hr₁ hr₂ hrη hmul (Nat.prime_of_mem_primeFactors hp) _

/-- The Dirichlet coefficient of zeta times three real-character L-series. The three moduli may differ. -/
noncomputable def fourCharacterCoeff
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (η : DirichletCharacter ℂ q₃) : ℕ → ℂ :=
  fun n ↦ (fourFoldMulR ψ₁ ψ₂ η n : ℂ)

/-- When the third character is the pointwise product of the other two, every coefficient is real and nonnegative. -/
theorem fourCharacterCoeff_nonneg_real
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η)
    (hmul : ∀ n : ℕ, η n=ψ₁ n*ψ₂ n) (n : ℕ) :
    0 ≤ (fourCharacterCoeff ψ₁ ψ₂ η n).re ∧ (fourCharacterCoeff ψ₁ ψ₂ η n).im = 0 :=
  ⟨by simpa [fourCharacterCoeff] using fourFoldMulR_nonneg hr₁ hr₂ hrη hmul n, by simp [fourCharacterCoeff]⟩

/-- The coefficient at one equals one for three real characters. -/
theorem fourCharacterCoeff_one
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η) :
    fourCharacterCoeff ψ₁ ψ₂ η 1 = 1 := by
  simp [fourCharacterCoeff, (fourFoldMulR_isMultiplicative hr₁ hr₂ hrη).map_one]

private lemma toC_mul_eq (f g : ArithmeticFunction ℝ) :
    (fun n ↦ ((f * g) n : ℂ)) = LSeries.convolution (fun n ↦ (f n : ℂ)) (fun n ↦ (g n : ℂ)) := by
  ext n
  simp [ArithmeticFunction.mul_apply, LSeries.convolution_def]

private lemma LSeriesSummable_toC_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) n : ℂ)) s := by
  refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mpr (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn, ↓reduceIte,
    Nat.cast_one, Complex.ofReal_one]

private lemma LSeriesSummable_toC_realCharArith {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (realCharArith ψ n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  by_cases hn : n = 0
  · simp [realCharArith, hn]
  · simp only [realCharArith, ArithmeticFunction.coe_mk, hn, ↓reduceIte, Complex.norm_real,
      Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_char_le_one ψ (n : ZMod q))

/-- The fourfold Dirichlet series converges absolutely to the right of one. -/
theorem fourCharacterCoeff_summable
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (η : DirichletCharacter ℂ q₃)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fourCharacterCoeff ψ₁ ψ₂ η) s := by
  unfold fourCharacterCoeff fourFoldMulR
  rw [toC_mul_eq, toC_mul_eq, toC_mul_eq]
  exact ((LSeriesSummable_toC_zeta hs).convolution (LSeriesSummable_toC_realCharArith ψ₁ hs)).convolution
    ((LSeriesSummable_toC_realCharArith ψ₂ hs).convolution
      (LSeriesSummable_toC_realCharArith η hs))

/-- The abscissa of absolute convergence of the fourfold series is at most one. -/
theorem fourCharacterCoeff_abscissa
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (η : DirichletCharacter ℂ q₃) :
    LSeries.abscissaOfAbsConv (fourCharacterCoeff ψ₁ ψ₂ η) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    fourCharacterCoeff_summable ψ₁ ψ₂ η (by simpa using hy)

/-- On the half-plane of absolute convergence the series is the product of zeta and the three original L-functions. -/
theorem fourCharacterCoeff_LSeries_eq [NeZero q₁] [NeZero q₂] [NeZero q₃]
    {ψ₁ : DirichletCharacter ℂ q₁} {ψ₂ : DirichletCharacter ℂ q₂} {η : DirichletCharacter ℂ q₃}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (hrη : IsReal η) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s *
      (DirichletCharacter.LFunction ψ₁ s * DirichletCharacter.LFunction ψ₂ s *
        DirichletCharacter.LFunction η s) =
      LSeries (fourCharacterCoeff ψ₁ ψ₂ η) s := by
  have hz_eq : LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) n : ℂ)) s =
      riemannZeta s := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_congr (fun {n} hn ↦ by
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn, ↓reduceIte,
        Nat.cast_one, Complex.ofReal_one]) s
  have hchar_eq : ∀ {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m), IsReal ψ →
      LSeries (fun n ↦ (realCharArith ψ n : ℂ)) s = DirichletCharacter.LFunction ψ s := by
    intro m _ ψ hrψ
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    simp only [realCharArith, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
    exact Complex.ext rfl (hrψ (n : ZMod m)).symm
  have hs0 := LSeriesSummable_toC_zeta hs
  have hs1 := LSeriesSummable_toC_realCharArith ψ₁ hs
  have hs2 := LSeriesSummable_toC_realCharArith ψ₂ hs
  have hs12 := LSeriesSummable_toC_realCharArith η hs
  unfold fourCharacterCoeff fourFoldMulR
  rw [toC_mul_eq, toC_mul_eq, toC_mul_eq,
    LSeries_convolution' (hs0.convolution hs1) (hs2.convolution hs12),
    LSeries_convolution' hs0 hs1, LSeries_convolution' hs2 hs12,
    hz_eq, hchar_eq ψ₁ hr₁, hchar_eq ψ₂ hr₂, hchar_eq η hrη]
  ring

end AnalyticNumberTheory.DirichletLFunctions

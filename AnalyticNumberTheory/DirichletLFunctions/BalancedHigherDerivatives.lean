import AnalyticNumberTheory.DirichletLFunctions.PolyaHigherDerivatives
import AnalyticNumberTheory.AnalyticTools.Summation.PowerSumMajorants

/-! # Balanced character derivative bounds near the line one -/

noncomputable section

open Complex Finset
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {M : ℕ}

/-- Once the cutoff reaches the Pólya–Vinogradov scale, the tail costs a single power X^(1−σ). -/
theorem norm_iteratedDeriv_LFunction_balanced (hq : 2 ≤ q) (hχ : χ ≠ 1) (hσ : 1/2 ≤ s.re)
    (hM : Real.sqrt q*Real.log q*(1+‖s‖) ≤ ((M+1 : ℕ) : ℝ)) (k : ℕ) :
    let X := ((M+1 : ℕ) : ℝ)
    ‖iteratedDeriv k χ.LFunction s‖ ≤ (4+Real.log X)^k *
      ((∑ n ∈ Icc 1 (M+1), (n : ℝ)^(-s.re)) + 16*Real.exp 1*(k.factorial : ℝ)*X^(1-s.re)) := by
  intro X
  let P := dirichletPoly (fun n : ℕ => (-Complex.log n)^k*χ n) M s
  let L := 4+Real.log X
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_pos M
  have hX0 := zero_lt_one.trans_le hX
  have hlog := Real.log_nonneg hX
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hpow : Real.sqrt q*Real.log q*(1+‖s‖)*X^(-s.re) ≤ X^(1-s.re) := by
    apply (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hX0.le _)).trans_eq
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have ht := norm_iteratedDeriv_LFunction_sub_polynomial_polya hq hχ hσ M k
  change ‖iteratedDeriv k χ.LFunction s-P‖ ≤ _ at ht
  have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 16*Real.exp 1*(k.factorial : ℝ)*L^k by positivity)
  have htail : ‖iteratedDeriv k χ.LFunction s-P‖ ≤ L^k*(16*Real.exp 1*(k.factorial : ℝ)*X^(1-s.re)) := by
    apply ht.trans
    convert hh using 1 <;> dsimp only [X,L] <;> ring
  have hpoly := norm_iteratedDeriv_dirichletPoly_le k (fun n : ℕ => χ n) (fun n => χ.norm_le_one n) M s
  rw [iteratedDeriv_dirichletPoly] at hpoly
  have hsum : (∑ n ∈ Icc 1 M, (n : ℝ)^(-s.re)) ≤ ∑ n ∈ Icc 1 (M+1), (n : ℝ)^(-s.re) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ _)) (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hm : ‖P‖ ≤ L^k*(∑ n ∈ Icc 1 (M+1), (n : ℝ)^(-s.re)) := hpoly.trans
    (mul_le_mul (pow_le_pow_left₀ hlog (by dsimp [L]; linarith) k) hsum
      (sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hL _))
  apply (norm_le_norm_sub_add (iteratedDeriv k χ.LFunction s) P).trans ((add_le_add htail hm).trans_eq ?_)
  ring

/-- Below σ = 1 the transition quotient (X^(1−σ)−1)/(1−σ) gives the sharper near-one estimate. -/
theorem norm_iteratedDeriv_LFunction_balanced_subunit (hq : 2 ≤ q) (hχ : χ ≠ 1)
    (hσ : 1/2 ≤ s.re) (hs1 : s.re < 1) (hM : Real.sqrt q*Real.log q*(1+‖s‖) ≤ ((M+1 : ℕ) : ℝ))
    (k : ℕ) :
    let X := ((M+1 : ℕ) : ℝ)
    ‖iteratedDeriv k χ.LFunction s‖ ≤ (4+Real.log X)^k *
      (1+(X^(1-s.re)-1)/(1-s.re)+16*Real.exp 1*(k.factorial : ℝ)*X^(1-s.re)) := by
  intro X
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_pos M
  have h := sum_rpow_neg_le_one_add_power_integral (by linarith : 0 ≤ s.re) hs1.ne hX
  rw [show ⌊X⌋₊=M+1 from Nat.floor_natCast _] at h
  apply (norm_iteratedDeriv_LFunction_balanced hq hχ hσ hM k).trans
  gcongr

/-- A simultaneous logarithmic bound valid on both sides of σ = 1, with no singular factor at that line. -/
theorem norm_iteratedDeriv_LFunction_balanced_log (hq : 2 ≤ q) (hχ : χ ≠ 1)
    (hσ : 1/2 ≤ s.re) (hM : Real.sqrt q*Real.log q*(1+‖s‖) ≤ ((M+1 : ℕ) : ℝ)) (k : ℕ) :
    let X := ((M+1 : ℕ) : ℝ)
    ‖iteratedDeriv k χ.LFunction s‖ ≤ (1+16*Real.exp 1*(k.factorial : ℝ))*
      X^(max (1-s.re) 0)*(4+Real.log X)^(k+1) := by
  intro X
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_pos M
  have hlog := Real.log_nonneg hX
  let L := 4+Real.log X
  let V := X^(max (1-s.re) 0)
  let D := 16*Real.exp 1*(k.factorial : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hV : 0 ≤ V := Real.rpow_nonneg (zero_le_one.trans hX) _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h := sum_rpow_neg_le_max_power_log (σ := s.re) hX
  rw [show ⌊X⌋₊=M+1 from Nat.floor_natCast _] at h
  have hS : (∑ n ∈ Icc 1 (M+1), (n : ℝ)^(-s.re)) ≤ V*L :=
    h.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hV)
  have hp : D*X^(1-s.re) ≤ D*(V*L) := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hX (le_max_left ..)).trans (le_mul_of_one_le_right hV hL)) hD
  apply (norm_iteratedDeriv_LFunction_balanced hq hχ hσ hM k).trans
  change L^k*(_+D*X^(1-s.re)) ≤ (1+D)*V*L^(k+1)
  apply (mul_le_mul_of_nonneg_left (add_le_add hS hp) (pow_nonneg (zero_le_one.trans hL) k)).trans_eq
  ring

end AnalyticNumberTheory.DirichletLFunctions

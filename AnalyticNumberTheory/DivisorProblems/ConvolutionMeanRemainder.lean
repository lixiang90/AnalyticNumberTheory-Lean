import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola
import Mathlib.Analysis.Complex.Basic

/-! # A square-root remainder in the mean of a divisor convolution

One factor has bounded partial sums and a harmonic sum approaching L
with error K/u. The other has summatory function Du with bounded error.
The Dirichlet hyperbola identity then gives the main term D L x with
an explicit square-root remainder for bounded coefficients.
-/

noncomputable section

open Finset
open scoped LSeries.notation

namespace AnalyticNumberTheory.DivisorProblems

/-- A bounded character-type factor and a factor of mean D have convolution mean DL with square-root error. -/
theorem norm_partialSum_convolution_sub_linear_le (f g : ℕ → ℂ) {D ell : ℂ} {B E K : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖partialSum f t‖ ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → ‖partialSum g t-D*(t : ℂ)‖ ≤ E)
    (hK : ∀ t : ℝ, 1 ≤ t → ‖(∑ n ∈ Icc 1 ⌊t⌋₊, f n/(n : ℂ))-ell‖ ≤ K/t)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖partialSum (f ⍟ g) x-D*(x : ℂ)*ell‖ ≤ (E+2*B+‖D‖*K)*Real.sqrt x := by
  let U := Real.sqrt x
  let S := Icc 1 ⌊U⌋₊
  let A (n : ℕ) := f n * (partialSum g (x/n) - D*((x/(n : ℝ) : ℝ) : ℂ))
  let T (n : ℕ) := g n * (partialSum f (x/n)-partialSum f U)
  let J := ∑ n ∈ S, f n/(n : ℂ)
  have hx0 : 0 ≤ x := by linarith
  have hU1 : 1 ≤ U := by simpa [U] using Real.sqrt_le_sqrt hx
  have hU : 0 < U := by linarith
  have hB0 := (norm_nonneg _).trans (hB 0 le_rfl)
  have hE0 := (norm_nonneg _).trans (hE 0 le_rfl)
  have hbatch {w : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n ∈ S, ‖w n‖ ≤ C) :
      ‖∑ n ∈ S, w n‖ ≤ C*U := by
    calc
      _ ≤ ∑ _n ∈ S, C := norm_sum_le_of_le _ hw
      _ = (⌊U⌋₊ : ℝ)*C := by simp [S, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ C*U := by rw [mul_comm C U]; exact mul_le_mul_of_nonneg_right (Nat.floor_le hU.le) hC
  have hA : ‖∑ n ∈ S, A n‖ ≤ E*U := by
    refine hbatch hE0 fun n _ => ?_
    dsimp only [A]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (hE _ (div_nonneg hx0 (Nat.cast_nonneg _)))
  have hT : ‖∑ n ∈ S, T n‖ ≤ (2*B)*U := by
    refine hbatch (by linarith) fun n _ => ?_
    dsimp only [T]
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hg n)).trans
    calc
      _ ≤ ‖partialSum f (x/n)‖+‖partialSum f U‖ := norm_sub_le ..
      _ ≤ B+B := add_le_add (hB _ (div_nonneg hx0 (Nat.cast_nonneg _))) (hB U hU.le)
      _ = _ := by ring
  have hR : ‖D*(x : ℂ)*(J-ell)‖ ≤ (‖D‖*K)*U := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
    calc
      _ ≤ (‖D‖*x)*(K/U) := mul_le_mul_of_nonneg_left (hK U hU1) (mul_nonneg (norm_nonneg _) hx0)
      _ = (‖D‖*K)*(x/U) := by ring
      _ = _ := by rw [(div_eq_iff hU.ne').mpr (Real.mul_self_sqrt hx0).symm]
  have hfirst : (∑ n ∈ S, f n * partialSum g (x/n)) = D*(x : ℂ)*J + ∑ n ∈ S, A n := by
    dsimp only [J, A]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    ring
  have hsecond : (∑ n ∈ S, g n * partialSum f (x/n))-partialSum f U*partialSum g U = ∑ n ∈ S, T n := by
    simp only [T, mul_sub, sum_sub_distrib, ← sum_mul]
    change _ - partialSum f U*partialSum g U = _ - partialSum g U*partialSum f U
    ring
  have he : partialSum (f ⍟ g) x - D*(x : ℂ)*ell =
      ((∑ n ∈ S, A n)+(∑ n ∈ S, T n)) + D*(x : ℂ)*(J-ell) := by
    rw [dirichlet_hyperbola_sqrt]
    change (∑ n ∈ S, f n * partialSum g (x/n)) + (∑ n ∈ S, g n * partialSum f (x/n)) -
      partialSum f U*partialSum g U-D*(x : ℂ)*ell = _
    rw [hfirst, ← hsecond]
    ring
  rw [he]
  calc
    _ ≤ (‖∑ n ∈ S, A n‖+‖∑ n ∈ S, T n‖)+‖D*(x : ℂ)*(J-ell)‖ :=
      (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ E*U+(2*B)*U+(‖D‖*K)*U := add_le_add (add_le_add hA hT) hR
    _ = _ := by ring

end AnalyticNumberTheory.DivisorProblems

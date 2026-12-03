import AnalyticNumberTheory.PrimeDistribution.CharacterRectangleZeros
import AnalyticNumberTheory.DirichletLFunctions.SymmetricGoodOrdinates
import AnalyticNumberTheory.DirichletLFunctions.HalfIntegerLogDerivative

/-! # Good Perron rectangles uniformly in the conductor and truncation height -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

private theorem log_height_on_rectangle {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {σ y : ℝ}
    (hs : σ ∈ Icc (characterPerronLeftEdge n) 3) (hy : |y| ≤ (n : ℝ)+1) :
    Real.log ((q : ℝ)*(‖(σ : ℂ)+y*I‖+2)) ≤ 2*Real.log ((q : ℝ)*((n : ℝ)+3)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hs' : |σ| ≤ 2*n+3 := by
    obtain ⟨hl, hr⟩ := hs
    dsimp [characterPerronLeftEdge] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := Complex.norm_le_abs_re_add_abs_im ((σ : ℂ)+y*I)
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    add_im, mul_I_im, zero_add] at hh
  have hnorm : ‖(σ : ℂ)+y*I‖+2 ≤ ((n : ℝ)+3)^2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hq₂ : (q : ℝ) ≤ (q : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α:=ℝ) q)]
  calc
    _ ≤ Real.log (((q : ℝ)*((n : ℝ)+3))^2) := by
      apply Real.log_le_log (mul_pos (by linarith) (by positivity))
      rw [mul_pow]
      exact mul_le_mul hq₂ hnorm (by positivity) (sq_nonneg _)
    _ = _ := by rw [Real.log_pow]; norm_num

/-- There is a good height in every unit interval with horizontal logarithmic
derivative O(log²(q(n+3))) and negative vertical derivative O(log(q(n+3))).
The absolute constants hold for all relative sizes of q and n. -/
theorem exists_uniform_characterPerron_rectangle_heights :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∃ t : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) ∧
      (∀ n : ℕ, ∀ z : ℂ, |z.im| = t n → χ.LFunction z ≠ 0) ∧
      ∀ n : ℕ, (∀ σ ∈ Icc (characterPerronLeftEdge n) 3, ∀ y : ℝ, |y| = t n →
          ‖logDeriv χ.LFunction ((σ : ℂ)+y*I)‖ ≤ C*(Real.log ((q : ℝ)*((n : ℝ)+3)))^2) ∧
        (∀ y : ℝ, |y| ≤ t n →
          ‖logDeriv χ.LFunction ((characterPerronLeftEdge n : ℂ)+y*I)‖ ≤
            C*Real.log ((q : ℝ)*((n : ℝ)+3))) := by
  obtain ⟨δ, A, hδ, hA, HA⟩ := exists_symmetric_good_ordinate_sequence
  obtain ⟨B, hB, HB⟩ := norm_logDeriv_LFunction_half_integer
  refine ⟨4*A+2*B, by positivity, ?_⟩
  intro q _ hq χ hp
  obtain ⟨t, _, _, Ht⟩ := HA hq hp
  have hloc (n : ℕ) : (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1 := by
    obtain ⟨hl, hr⟩ := (Ht n).1
    constructor <;> linarith
  have hlog (n : ℕ) : 0 ≤ Real.log ((q : ℝ)*((n : ℝ)+3)) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos q) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  refine ⟨t, hloc, ?_, ?_⟩
  · intro n z hz
    apply (Ht n).2.1
    rw [hz, sub_self, abs_zero]
    exact div_nonneg hδ.le (by linarith [hlog n])
  · intro n
    constructor
    · intro σ hs y hy
      have h := (Ht n).2.2 ((σ : ℂ)+y*I) (by simpa using hy)
      have hh := log_height_on_rectangle hq n hs (hy.le.trans (hloc n).2)
      have hp₀ := (conductor_log_bounds hq (norm_nonneg ((σ : ℂ)+y*I))).1
      calc
        _ ≤ A*(Real.log ((q : ℝ)*(‖(σ : ℂ)+y*I‖+2)))^2 := h
        _ ≤ A*(2*Real.log ((q : ℝ)*((n : ℝ)+3)))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hh 2) hA.le
        _ = (4*A)*(Real.log ((q : ℝ)*((n : ℝ)+3)))^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · intro y hy
      let a := characterPerronLeftEdge n
      have ha : a ≤ 3 := by dsimp [a, characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h := HB hq hp (2*n) ((a : ℂ)+y*I) (by simp [a, characterPerronLeftEdge])
      have hh := log_height_on_rectangle hq n (show a ∈ Icc (characterPerronLeftEdge n) 3 from
        ⟨le_rfl,ha⟩) (hy.trans (hloc n).2)
      calc
        _ ≤ B*Real.log ((q : ℝ)*(‖(a : ℂ)+y*I‖+2)) := h
        _ ≤ B*(2*Real.log ((q : ℝ)*((n : ℝ)+3))) := mul_le_mul_of_nonneg_left hh hB.le
        _ = (2*B)*Real.log ((q : ℝ)*((n : ℝ)+3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hlog n)

end AnalyticNumberTheory.PrimeDistribution

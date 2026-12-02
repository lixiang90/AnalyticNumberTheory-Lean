import AnalyticNumberTheory.DirichletLFunctions.Truncation
import AnalyticNumberTheory.DirichletSeries.OrdinaryCoefficientNorms

/-! # Convergence abscissae of Dirichlet character series

A nonprincipal character has bounded coefficient sums, so the truncation
error goes to zero in the open right half-plane. On the progression
n ≡ 1 mod q, the terms fail to decay when the real part is nonpositive.
The nonnegative coefficients of a principal character give it the same
ordered and absolute convergence abscissae.
-/

noncomputable section

open Finset Complex Filter AnalyticNumberTheory.DirichletSeries
open scoped Topology Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- In the open right half-plane the ordered character series tends to its continued L-function. -/
theorem tendsto_dirichletPartialSum_LFunction (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (dirichletPartialSum (fun n : ℕ => χ n) s) atTop (𝓝 (χ.LFunction s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H := ((tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (q : ℝ)
  have H' := H.mul_const (1+‖s‖/s.re)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun N : ℕ => (q : ℝ)*(N : ℝ)^(-s.re)*(1+‖s‖/s.re)) _ (by simpa using H')
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev, ← dirichletPoly_eq_dirichletPartialSum]
  exact norm_sub_dirichletPoly_le hχ hN hs

/-- No character series converges in its natural order at any point with nonpositive real part. -/
theorem not_dirichletConvergesAt_character_of_nonpos (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re ≤ 0) :
    ¬ DirichletConvergesAt (fun n : ℕ => χ n) s := by
  intro H
  have ht : ∀ᶠ n : ℕ in atTop, ‖LSeries.term (fun m : ℕ => χ m) s (n+1)‖ < 1 :=
    H.tendsto_succ_term.norm.eventually_lt_const (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  have hh := hN (N*q) (Nat.le_mul_of_pos_right N (NeZero.pos q))
  have hn : 1 ≤ ((N*q+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (N*q)
  have hχone : χ (N*q+1 : ℕ) = 1 := by simp
  rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero _), hχone, norm_one] at hh
  have hpow : ((N*q+1 : ℕ) : ℝ)^s.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn hs
  exact (not_lt_of_ge ((one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _)).mpr hpow)) hh

/-- The ordered series of a nonprincipal character converges precisely when Re(s)>0. -/
theorem dirichletConvergesAt_character_iff (hχ : χ ≠ 1) (s : ℂ) :
    DirichletConvergesAt (fun n : ℕ => χ n) s ↔ 0 < s.re := by
  exact ⟨fun h => lt_of_not_ge (fun hs => not_dirichletConvergesAt_character_of_nonpos χ hs h),
    fun hs => ⟨_, tendsto_dirichletPartialSum_LFunction hχ hs⟩⟩

/-- The ordered convergence abscissa is one for the principal character and zero for each nonprincipal character. -/
theorem abscissaOfConvergence_character (χ : DirichletCharacter ℂ q) :
    abscissaOfConvergence (fun n : ℕ => χ n) = if χ=1 then 1 else 0 := by
  classical
  by_cases hχ : χ=1
  · subst χ
    simp only [↓reduceIte]
    let a (n : ℕ) : ℂ := (1 : DirichletCharacter ℂ q) n
    have he (n : ℕ) : (‖a n‖ : ℂ) = a n := by
      by_cases hu : IsUnit (n : ZMod q)
      · simp [a, MulChar.one_apply hu]
      · simp [a, MulChar.map_nonunit _ hu]
    calc
      _ = LSeries.abscissaOfAbsConv a := by
        simpa only [he] using (abscissaOfAbsConv_eq_abscissaOfConvergence_norm a).symm
      _ = 1 := DirichletCharacter.abscissaOfAbsConv_eq_one (NeZero.ne q) (1 : DirichletCharacter ℂ q)
  · rw [ite_eq_right hχ]
    apply le_antisymm
    · apply EReal.le_of_forall_lt_iff_le.mp
      intro x hx
      have hx' : 0 < x := by exact_mod_cast hx
      simpa using abscissaOfConvergence_le_of_dirichletConvergesAt
        ((dirichletConvergesAt_character_iff hχ (x : ℂ)).mpr hx')
    · by_contra! H
      exact not_dirichletConvergesAt_character_of_nonpos χ (s := 0) (by simp)
        (dirichletConvergesAt_of_abscissaOfConvergence_lt_re (by simpa using H))

end AnalyticNumberTheory.DirichletLFunctions

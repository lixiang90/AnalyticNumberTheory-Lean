import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierMeshError
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Failure of uniform Fourier convergence across a character jump

At the first positive residue the character value is one. The midpoint
of the jump is one half and the function immediately to its right has
value one. The continuous finite Fourier sums therefore cannot converge
uniformly on the whole real line.
-/

noncomputable section

open Filter Set AnalyticNumberTheory.ExponentialSums
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem characterMidpoint_first_cell (hne : χ ≠ 1) {t : ℝ} (ht : t ∈ Ioo (1/(q : ℝ)) (2/(q : ℝ))) :
    characterSummatoryMidpoint χ t = 1 := by
  have hq := three_le_level_of_ne_one hne
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have h1 : 1 < (q : ℝ)*t := by rw [mul_comm]; exact (div_lt_iff₀ hp).mp ht.1
  have h2 : (q : ℝ)*t < 2 := by rw [mul_comm]; exact (lt_div_iff₀ hp).mp ht.2
  have hni : ¬ ∃ m : ℤ, (q : ℝ)*t = m := by
    rintro ⟨m, hm⟩
    rw [hm] at h1 h2
    have hm1 : (1 : ℤ) < m := by exact_mod_cast h1
    have hm2 : m < (2 : ℤ) := by exact_mod_cast h2
    omega
  rw [characterSummatoryMidpoint_eq_step_sub_half hne, ite_eq_right hni, sub_zero,
    characterSummatoryStep_on_cell χ (n := 1) (by omega) (by simpa only [Set.mem_Ico, Nat.cast_one, one_add_one_eq_two] using (show 1/(q : ℝ) ≤ t ∧ t < 2/q from ⟨ht.1.le, ht.2⟩))]
  simp

/-- The midpoint of the first positive character jump is discontinuous, since the jump has size χ(1)=1. -/
theorem not_continuousAt_characterSummatoryMidpoint (hne : χ ≠ 1) :
    ¬ ContinuousAt (characterSummatoryMidpoint χ) (1/(q : ℝ)) := by
  have hq := three_le_level_of_ne_one hne
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 1/(q : ℝ) < 2/(q : ℝ) := (div_lt_div_iff_of_pos_right hp).mpr (by norm_num)
  have hs := characterSummatoryStep_on_cell χ (n := 1) (by omega) (y := 1/(q : ℝ))
    (by simpa only [Set.mem_Ico, Nat.cast_one, one_add_one_eq_two] using (show 1/(q : ℝ) ≤ 1/q ∧ 1/(q : ℝ) < 2/q from ⟨le_rfl, hu⟩))
  have hm := characterSummatoryMidpoint_on_grid hne (1 : ℤ)
  simp only [Int.cast_one] at hm
  have hv : characterSummatoryMidpoint χ (1/(q : ℝ)) = (1/2 : ℂ) := by rw [hm, hs]; norm_num
  have hr : Tendsto (characterSummatoryMidpoint χ) (𝓝[>] (1/(q : ℝ))) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with t ht htu
    exact (characterMidpoint_first_cell hne ⟨ht, htu⟩).symm
  intro hc
  have he := tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi (1/(q : ℝ)))).tendsto hr
  rw [hv] at he
  norm_num at he

/-- On the whole real line the continuous symmetric Fourier polynomials do not converge uniformly to the midpoint sum. -/
theorem not_tendstoUniformly_characterFourierPartialSum (hne : χ ≠ 1) :
    ¬ TendstoUniformly (fun H : ℕ => characterFourierPartialSum χ H) (characterSummatoryMidpoint χ) atTop := by
  have hc (H : ℕ) : Continuous (characterFourierPartialSum χ H) := by
    unfold characterFourierPartialSum e
    fun_prop
  intro hu
  exact not_continuousAt_characterSummatoryMidpoint hne
    (hu.continuous (Eventually.of_forall hc).frequently).continuousAt

end AnalyticNumberTheory.DirichletLFunctions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Integer distances near a Perron cutoff -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.DirichletSeries

private lemma harmonic_Icc_le_one_add_log (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ ≤ 1 + Real.log (max M 1 : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hmax_m : (max (m : ℝ) 1) = (m : ℝ) := max_eq_left (by exact_mod_cast hm_pos)
      have hmax_ms : (max ((m + 1 : ℕ) : ℝ) 1) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hm1_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hdiv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) > 0 := div_pos hm_r hm1_r
        have hlog := Real.log_le_sub_one_of_pos hdiv
        rw [Real.log_div hm_r.ne' hm1_r.ne'] at hlog
        have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          field_simp [hm1_r.ne']
          ring
        linarith
      rw [hsplit, Finset.sum_insert (by simp), hmax_ms]
      rw [hmax_m] at ih
      linarith

/-- The sum of reciprocal distances over integers up to 2x, after removing
distances below one, is at most 12 log x. The bound includes integral cutoffs. -/
theorem perron_harmonic_near_band_sum {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0) ≤
      12 * Real.log x := by
  let N : ℕ := ⌊x⌋₊
  let M : ℕ := ⌊2 * x⌋₊
  have hNM : N ≤ M := Nat.floor_mono (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have hx_ge0 : 0 ≤ x := by linarith
  have hfl_le : (N : ℝ) ≤ x := Nat.floor_le hx_ge0
  have hx_lt_fl : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hIcc_split :
      Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  rw [hIcc_split, Finset.sum_union hdisj]
  have hleft :
      (∑ n ∈ Finset.Icc 1 N, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
        1 + (1 + Real.log (max M 1 : ℝ)) := by
    let S1 : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ n = N)
    let S2 : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ n < N)
    have hS_eq : Finset.Icc 1 N = S1 ∪ S2 := by
      ext n
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hS_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [S1, S2, Finset.mem_filter] at hn1 hn2
      omega
    rw [hS_eq, Finset.sum_union hS_disj]
    have hS1_le : (∑ n ∈ S1, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤ 1 := by
      have hcard : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [S1, Finset.mem_filter] at ha hb; omega
      have h1 : (∑ n ∈ S1, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
          S1.card • (1 : ℝ) :=
        Finset.sum_le_card_nsmul S1 _ 1 fun n _ ↦ by
          split_ifs with h1
          · exact inv_le_one_of_one_le₀ h1
          · exact zero_le_one
      have h2 : (S1.card • (1 : ℝ)) ≤ 1 := by
        simpa [nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hcard
      exact h1.trans h2
    have hS2_le :
        (∑ n ∈ S2, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
      have h1 :
          (∑ n ∈ S2, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
            ∑ n ∈ S2, (((N - n : ℕ) : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hn
        split_ifs with h1
        · have hk_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - n)
          have hle : ((N - n : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
            have hn_le : (n : ℝ) ≤ N := by exact_mod_cast hn.2.le
            have heq_sub : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := Nat.cast_sub hn.2.le
            rw [heq_sub, abs_of_nonneg (by linarith)]
            linarith
          exact inv_anti₀ hk_pos hle
        · positivity
      have h2 :
          (∑ n ∈ S2, (((N - n : ℕ) : ℝ)⁻¹)) = ∑ k ∈ S2.image (fun n ↦ N - n), (k : ℝ)⁻¹ := by
        refine (Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) fun a ha b hb hab ↦ ?_).symm
        dsimp only [S2] at ha hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have hsub : S2.image (fun n ↦ N - n) ⊆ Finset.Icc 1 M := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      have h3 : (∑ k ∈ S2.image (fun n ↦ N - n), (k : ℝ)⁻¹) ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      exact h1.trans (h2 ▸ h3)
    exact add_le_add hS1_le (hS2_le.trans (harmonic_Icc_le_one_add_log M))
  have hright :
      (∑ n ∈ Finset.Icc (N + 1) M, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
        1 + (1 + Real.log (max M 1 : ℝ)) := by
    let T1 : Finset ℕ := (Finset.Icc (N + 1) M).filter (fun n ↦ n = N + 1)
    let T2 : Finset ℕ := (Finset.Icc (N + 1) M).filter (fun n ↦ N + 1 < n)
    have hT_eq : Finset.Icc (N + 1) M = T1 ∪ T2 := by
      ext n
      simp only [T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hT_disj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [T1, T2, Finset.mem_filter] at hn1 hn2
      omega
    rw [hT_eq, Finset.sum_union hT_disj]
    have hT1_le : (∑ n ∈ T1, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤ 1 := by
      have hcard : T1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [T1, Finset.mem_filter] at ha hb; omega
      have h1 : (∑ n ∈ T1, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
          T1.card • (1 : ℝ) :=
        Finset.sum_le_card_nsmul T1 _ 1 fun n _ ↦ by
          split_ifs with h1
          · exact inv_le_one_of_one_le₀ h1
          · exact zero_le_one
      have h2 : (T1.card • (1 : ℝ)) ≤ 1 := by
        simpa [nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hcard
      exact h1.trans h2
    have hT2_le :
        (∑ n ∈ T2, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
      have h1 :
          (∑ n ∈ T2, (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)) ≤
            ∑ n ∈ T2, (((n - (N + 1) : ℕ) : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        simp only [T2, Finset.mem_filter, Finset.mem_Icc] at hn
        split_ifs with h1
        · have hk_pos : (0 : ℝ) < ((n - (N + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < n - (N + 1))
          have hle : ((n - (N + 1) : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
            have heq_sub : ((n - (N + 1) : ℕ) : ℝ) = (n : ℝ) - ((N : ℝ) + 1) := by
              rw [Nat.cast_sub hn.2.le]
              push_cast
              ring
            rw [heq_sub, abs_sub_comm, abs_of_nonneg (by
              have hleN1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn.2.le
              linarith)]
            linarith
          exact inv_anti₀ hk_pos hle
        · positivity
      have h2 :
          (∑ n ∈ T2, (((n - (N + 1) : ℕ) : ℝ)⁻¹)) =
            ∑ k ∈ T2.image (fun n ↦ n - (N + 1)), (k : ℝ)⁻¹ := by
        refine (Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ)⁻¹) fun a ha b hb hab ↦ ?_).symm
        dsimp only [T2] at ha hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have hsub : T2.image (fun n ↦ n - (N + 1)) ⊆ Finset.Icc 1 M := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [T2, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      have h3 : (∑ k ∈ T2.image (fun n ↦ n - (N + 1)), (k : ℝ)⁻¹) ≤
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      exact h1.trans (h2 ▸ h3)
    exact add_le_add hT1_le (hT2_le.trans (harmonic_Icc_le_one_add_log M))
  have hlogM : Real.log (max M 1 : ℝ) ≤ Real.log 2 + Real.log x := by
    have hmax_le : (max M 1 : ℝ) ≤ 2 * x := by
      have hM_le : (M : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
      exact max_le hM_le (by linarith)
    calc
      Real.log (max M 1 : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (by positivity) hmax_le
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
  have h1_le : (1 : ℝ) ≤ 2 * Real.log x := by linarith
  linarith [hleft, hright, hlogM, hlogx, h1_le]

/-- Only the floor and its successor lie within distance strictly less than one
of a nonnegative cutoff. -/
theorem mem_floor_pair_of_abs_sub_lt_one {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : |x - (n : ℝ)| < 1) : n ∈ ({⌊x⌋₊, ⌊x⌋₊ + 1} : Finset ℕ) := by
  have hlo := Nat.floor_le hx
  have hhi := Nat.lt_floor_add_one x
  have h := abs_lt.mp hn
  simp only [mem_insert, mem_singleton]
  by_contra he
  have hcases : n + 1 ≤ ⌊x⌋₊ ∨ ⌊x⌋₊ + 2 ≤ n := by omega
  rcases hcases with hleft | hright
  · have hh : (n : ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast hleft
    linarith
  · have hh : (⌊x⌋₊ : ℝ) + 2 ≤ n := by exact_mod_cast hright
    linarith

/-- At most two natural numbers in any finite set can contribute a distance
strictly less than one. -/
theorem card_filter_abs_sub_lt_one_le_two {x : ℝ} (hx : 0 ≤ x) (S : Finset ℕ) :
    (S.filter fun n : ℕ => |x - (n : ℝ)| < 1).card ≤ 2 := by
  apply le_trans (card_le_card (t := {⌊x⌋₊, ⌊x⌋₊ + 1}) _ ) card_le_two
  exact fun n hn => mem_floor_pair_of_abs_sub_lt_one hx (mem_filter.mp hn).2

end AnalyticNumberTheory.DirichletSeries

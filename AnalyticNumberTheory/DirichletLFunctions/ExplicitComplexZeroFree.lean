import AnalyticNumberTheory.DirichletLFunctions.ComplexZeroInequality

/-! # An explicit zero-free strip for nonreal Dirichlet characters -/

noncomputable section

open Complex Real Filter

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At large analytic conductor, a double logarithm of the level is uniformly
smaller than any positive multiple of the logarithm of the analytic conductor. -/
theorem loglog_level_le_analytic_conductor {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ (q : ℕ) (t : ℝ), Y₀ ≤ (q : ℝ) * (|t| + 2) →
      1 ≤ Real.log ((q : ℝ) * (|t| + 2)) ∧
      B * (1 + Real.log (Real.log ((q : ℝ) + 2))) ≤ ε * Real.log ((q : ℝ) * (|t| + 2)) := by
  have hlarge : ∀ᶠ Y : ℝ in atTop, 1 ≤ Real.log Y ∧
      B * (1 + Real.log (Real.log Y)) ≤ ε * Real.log Y := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * B / ε),
      Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound
        (by positivity : 0 < ε / (2 * B)))] with Y hL hB₀ hsmall
    have hL₀ : 0 ≤ Real.log Y := by linarith
    change ‖Real.log (Real.log Y)‖ ≤ ε / (2 * B) * ‖Real.log Y‖ at hsmall
    rw [Real.norm_of_nonneg (Real.log_nonneg hL), Real.norm_of_nonneg hL₀] at hsmall
    have h₁ := (div_le_iff₀ hε).mp hB₀
    have h₂ : B * Real.log (Real.log Y) ≤ ε * Real.log Y / 2 :=
      (mul_le_mul_of_nonneg_left hsmall hB.le).trans_eq (by field_simp)
    exact ⟨hL, by linarith⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlarge
  refine ⟨max 4 M, le_max_left .., fun q t ht => ?_⟩
  let Y := (q : ℝ) * (|t| + 2)
  have hY := hM Y ((le_max_right ..).trans ht)
  have hq : (q : ℝ) + 2 ≤ Y := by
    have h₄ : 4 ≤ Y := (le_max_left ..).trans ht
    have h₂ : 2 * (q : ℝ) ≤ Y := by dsimp [Y]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg t)]
    linarith
  have hl := Real.log_le_log (by positivity : 0 < (q : ℝ) + 2) hq
  have hll := Real.log_le_log (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) q] : 1 < (q : ℝ) + 2)) hl
  exact ⟨hY.1, (mul_le_mul_of_nonneg_left (add_le_add_right hll 1) hB.le).trans hY.2⟩

/-- A rational upper bound for the explicit conductor coefficient. -/
theorem stechkinLogCoefficient_le : stechkinLogCoefficient ≤ 553/2000 := by
  have h₅ : Real.sqrt 5 ≤ (2237/1000 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 < Real.sqrt 5) h₅
  change (1 - 1 / Real.sqrt 5) / 2 ≤ _
  rw [one_div]
  norm_num at hinv
  linarith only [hinv]

private theorem explicit_stechkin_constants :
    2 / (7/20 : ℝ) + (2 * Real.sqrt 2 + 1) * stechkinLogCoefficient + 1/1000 <
      (2 * Real.sqrt 2) / (7/20 + 67/1000) := by
  have hsqrtLow : (1414/1000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrtHigh : Real.sqrt 2 ≤ (1415/1000 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hα : stechkinLogCoefficient ≤ 277/1000 := stechkinLogCoefficient_le.trans (by norm_num)
  have hprod : (2 * Real.sqrt 2 + 1) * stechkinLogCoefficient ≤
      (2830/1000 + 1) * (277/1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hα (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hsqrtHigh]) (by norm_num))
  calc
    _ ≤ 2 / (7/20 : ℝ) + (2830/1000 + 1) * (277/1000) + 1/1000 := by linarith only [hprod]
    _ < (2828/1000 : ℝ) / (7/20 + 67/1000) := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hsqrtLow]) (by norm_num)

/-- Every nonreal character, primitive or induced, has no zero in the closed
strip of width (67/1000)/log(q(|t|+2)) once q(|t|+2) is sufficiently large.
The absolute numerator 67/1000 is strictly greater than 1/15. -/
theorem complex_character_explicit_zero_free :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, IsComplexChar χ →
      ∀ s : ℂ, Y₀ ≤ (q : ℝ) * (|s.im| + 2) →
        1 - (67/1000) / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re → χ.LFunction s ≠ 0 := by
  obtain ⟨B, hB, H⟩ := complex_character_zero_pole_inequality
  obtain ⟨Y₀, hY₀, hsmall⟩ := loglog_level_le_analytic_conductor hB (by norm_num : (0 : ℝ) < 1/1000)
  refine ⟨Y₀, hY₀, fun {q} _ {χ} hχ s hY hstrip hz => ?_⟩
  have hn : χ ≠ 1 := fun h => hχ (by simp [h])
  have hright : s.re < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  let L := Real.log ((q : ℝ) * (|s.im| + 2))
  obtain ⟨hL, hE⟩ := hsmall q s.im hY
  change 1 ≤ L at hL
  have hL₀ : 0 < L := by linarith
  change 1 - (67/1000) / L ≤ s.re at hstrip
  have hcL : (67/1000 : ℝ) / L < 1 := (div_lt_iff₀ hL₀).mpr (by linarith)
  have hs : s ∈ CriticalStripZerosL χ := ⟨by linarith, hright, hz⟩
  let u : ℝ := 7/20
  let c : ℝ := 67/1000
  let a := 2 * Real.sqrt 2
  let σ := 1 + u / L
  have hu : 0 < u := by norm_num [u]
  have hσ : 1 < σ := by dsimp only [σ]; linarith [div_pos hu hL₀]
  have hσ' : σ ≤ 2 := by
    have h : u / L ≤ 1 := (div_le_iff₀ hL₀).mpr (by dsimp only [u]; linarith)
    dsimp only [σ]; linarith
  have hdist : 0 < σ - s.re := by linarith
  have hden : σ - s.re ≤ (u+c)/L := by rw [add_div]; dsimp only [σ,c]; linarith only [hstrip]
  have hlow : a / (u+c) * L ≤ a / (σ-s.re) := by
    calc
      _ = a / ((u+c)/L) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [a]; positivity) hdist hden
  have hmain := H hχ hs hσ hσ'
  change a / (σ-s.re) ≤ 2 / (σ-1) + (a+1) * stechkinLogCoefficient * L +
    B * (1 + Real.log (Real.log ((q:ℝ)+2))) at hmain
  have hid : 2 / (σ-1) = 2 / u * L := by dsimp only [σ]; rw [add_sub_cancel_left]; field_simp
  rw [hid] at hmain
  change B * (1 + Real.log (Real.log ((q:ℝ)+2))) ≤ 1/1000 * L at hE
  have hnum : 2 / u + (a+1) * stechkinLogCoefficient + 1/1000 < a / (u+c) :=
    explicit_stechkin_constants
  linarith only [hlow,hmain,hE,mul_lt_mul_of_pos_right hnum hL₀]

end AnalyticNumberTheory.DirichletLFunctions

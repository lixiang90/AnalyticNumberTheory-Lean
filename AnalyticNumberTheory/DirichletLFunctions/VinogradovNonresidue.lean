import AnalyticNumberTheory.DirichletLFunctions.NonresidueCutoffs

/-! # Vinogradov's bound for the least quadratic nonresidue

At logarithmic height L = log p, compare the primes between
exp(L/(2√e) + 2 log L − 1) and exp(L/2 + 2 log L). The two
logarithmic factors leave room for the error in Mertens' theorem.
-/

noncomputable section

open Filter AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem eventually_log_cutoff_scales {E : ℝ} (hE : 1 < E) :
    ∀ᶠ L : ℝ in atTop, 4*E+2 ≤ L ∧ 2*Real.log L ≤ L/4 ∧
      2 + 4*mertensOneBound ≤ (2 - 2/E)*Real.log L := by
  have hE₀ : 0 < E := by linarith
  have hc : 0 < 2-2/E := by
    have := (div_lt_iff₀ hE₀).mpr (show (2 : ℝ) < 2*E by linarith)
    linarith
  filter_upwards [eventually_ge_atTop (4*E+2),
    Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1/8),
    Real.tendsto_log_atTop.eventually_ge_atTop ((2+4*mertensOneBound)/(2-2/E))]
    with L hL hsmall hlarge
  have hL₀ : 1 ≤ L := by linarith
  simp only [id_eq, Real.norm_of_nonneg (Real.log_nonneg hL₀),
    Real.norm_of_nonneg (by linarith : 0 ≤ L)] at hsmall
  exact ⟨hL, by linarith, (div_le_iff₀ hc).mp hlarge |>.trans_eq (mul_comm ..)⟩

/-- For every sufficiently large odd prime, the least positive quadratic nonresidue is
strictly below p^(1/(2√e)) (log p)^2. -/
theorem eventually_leastQuadraticNonresidue_lt_vinogradov :
    ∀ᶠ p : ℕ in atTop, ∀ (hp' : p.Prime) (hp : p ≠ 2),
      (@leastQuadraticNonresidue p ⟨hp'⟩ hp : ℝ) <
        (p : ℝ) ^ (1/(2*Real.sqrt (Real.exp 1)) : ℝ) * (Real.log p)^2 := by
  let E := Real.exp (1/2)
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (by norm_num)
  have hE₀ : 0 < E := by linarith
  have ht : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_log_cutoff_scales hE)] with p hsc
  intro hp' hp
  let : Fact p.Prime := ⟨hp'⟩
  let L := Real.log p
  obtain ⟨hL, hsmall, hlarge⟩ := hsc
  change 4*E+2 ≤ L at hL
  change 2*Real.log L ≤ L/4 at hsmall
  change 2+4*mertensOneBound ≤ (2-2/E)*Real.log L at hlarge
  have hL₂ : 2 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
  let U := L/2 + 2*Real.log L
  let V := L/(2*E) + 2*Real.log L - 1
  have ha : L/(2*E) ≤ L/2 :=
    div_le_div_of_nonneg_left hL₀.le (by norm_num) (by linarith)
  have hV : 1 ≤ V := by
    have hh : 2 ≤ L/(2*E) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    dsimp only [V]
    linarith
  have hVU : V ≤ U := by dsimp only [V, U]; linarith
  have hUL : U < L := by dsimp only [U]; linarith
  have htwo : 2 ≤ Real.exp V :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : 2 ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hV)
  have hxy := Real.exp_le_exp.mpr hVU
  have hx : ⌊Real.exp U⌋₊ < p := (Nat.floor_lt (Real.exp_pos U).le).mpr (by
    have hh := Real.exp_lt_exp.mpr hUL
    simpa only [L, Real.exp_log hp₀] using hh)
  have hgap : U/E - V + 4*mertensOneBound ≤ -1 := by
    have he : U/E - V = 1 - (2-2/E)*Real.log L := by
      dsimp only [U, V]
      field_simp [hE₀.ne']
      ring
    rw [he]
    linarith
  have hexp₂ : Real.exp (2*Real.log L) = L^2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hL₀, pow_two]
  have hlen : Real.sqrt p * Real.log p * L ≤ 2*(⌊Real.exp U⌋₊ : ℝ) := by
    have he : Real.exp U = Real.sqrt p * L^2 := by
      rw [show U = L/2 + 2*Real.log L from rfl, Real.exp_add, hexp₂, Real.exp_half,
        show Real.exp L = (p : ℝ) from Real.exp_log hp₀]
    have hxf := Nat.lt_floor_add_one (Real.exp U)
    have hx₂ := htwo.trans hxy
    have hx' : Real.exp U ≤ 2*(⌊Real.exp U⌋₊ : ℝ) := by linarith
    change Real.sqrt p * L * L ≤ _
    simpa only [he, pow_two, mul_assoc] using hx'
  have hN := leastQuadraticNonresidue_le_of_log_cutoffs hp htwo hxy hx hL₀
    (by rw [Real.log_exp]; exact hVU.trans hUL.le)
    (by simpa only [Real.log_exp] using hgap) hlen
  have hpow : (p : ℝ) ^ (1/(2*Real.sqrt (Real.exp 1)) : ℝ) = Real.exp (L/(2*E)) := by
    rw [Real.rpow_def_of_pos hp₀, ← Real.exp_half]
    congr 1
    dsimp only [L, E]
    ring
  calc
    (leastQuadraticNonresidue p hp : ℝ) ≤ (⌊Real.exp V⌋₊ : ℝ) := by exact_mod_cast hN
    _ ≤ Real.exp V := Nat.floor_le (Real.exp_pos _).le
    _ < Real.exp (L/(2*E) + 2*Real.log L) := Real.exp_lt_exp.mpr (by dsimp only [V]; linarith)
    _ = _ := by rw [Real.exp_add, hexp₂, hpow]

/-- The exponent 1/(2√e) with an arbitrarily small fixed loss absorbs the logarithmic factor. -/
theorem eventually_leastQuadraticNonresidue_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (hp' : p.Prime) (hp : p ≠ 2),
      (@leastQuadraticNonresidue p ⟨hp'⟩ hp : ℝ) <
        (p : ℝ) ^ (1/(2*Real.sqrt (Real.exp 1)) + ε : ℝ) := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_leastQuadraticNonresidue_lt_vinogradov,
    ht.eventually ((isLittleO_log_rpow_rpow_atTop 2 hε).bound one_pos)]
    with p hN hb
  intro hp' hp
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
  have hlog : (Real.log p)^2 ≤ (p : ℝ)^ε := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hp₀.le ε), one_mul] using hb
  rw [Real.rpow_add hp₀]
  exact (hN hp' hp).trans_le (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hp₀.le _))

end AnalyticNumberTheory.DirichletLFunctions

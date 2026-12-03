import AnalyticNumberTheory.DirichletLFunctions.QuadraticValueConstants

/-! # Effective real-zero bounds in the logarithmic modulus range -/

noncomputable section

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The explicit coefficient in the exponent when the conductor is at most
L^(2-ε). It uses the arithmetic lower bound for a real primitive L-value. -/
def logPowerConductorGapConstant (ε : ℝ) : ℝ :=
  Real.pi/(864*(2+24/ε)^2)

/-- The logarithmic modulus cutoff gives a strictly positive gap coefficient. -/
theorem logPowerConductorGapConstant_pos {ε : ℝ} (hε : 0 < ε) :
    0 < logPowerConductorGapConstant ε := by
  unfold logPowerConductorGapConstant
  positivity

/-- Absorbing the two logarithms in the arithmetic conductor gap uses ε/6
of the available ε/2 exponent saved by the square root. -/
theorem sqrt_mul_log_sq_le_logPower {f L ε : ℝ} (hf : 1 ≤ f) (hL : 1 ≤ L)
    (hε : 0 < ε) (hfL : f ≤ L^(2-ε)) :
    Real.sqrt f*(Real.log (f+2))^2 ≤ (2+24/ε)^2 * L^(1-ε/3) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hpow := Real.one_le_rpow hL (by linarith : 0 ≤ ε/12)
  have hf₂ : f ≤ L^2 := hfL.trans (by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hL (by linarith : 2-ε ≤ 2))
  have hs : Real.sqrt f ≤ L^(1-ε/2) := by
    rw [Real.sqrt_eq_rpow]
    apply (Real.rpow_le_rpow (by linarith) hfL (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    rw [← Real.rpow_mul hL₀.le]
    congr 1 <;> ring
  have hl₃ : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hl := Real.log_le_rpow_div hL₀.le (by linarith : 0 < ε/12)
  have hlog : Real.log (f+2) ≤ (2+24/ε)*L^(ε/12) := calc
    _ ≤ Real.log (3*L^2) := Real.log_le_log (by linarith) (by
      linarith [one_le_pow₀ (n:=2) hL])
    _ = Real.log 3+2*Real.log L := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
    _ ≤ 2*L^(ε/12)+2*(L^(ε/12)/(ε/12)) :=
      add_le_add (by linarith) (mul_le_mul_of_nonneg_left hl (by norm_num))
    _ = _ := by field_simp; ring
  have hlogs := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ f+2)) hlog 2
  have he : L^(1-ε/2)*(L^(ε/12))^2 = L^(1-ε/3) := by
    rw [sq,← Real.rpow_add hL₀ (ε/12) (ε/12),← Real.rpow_add hL₀]
    congr 1 <;> ring
  calc
    _ ≤ L^(1-ε/2)*((2+24/ε)*L^(ε/12))^2 := mul_le_mul hs hlogs (sq_nonneg _) (by positivity)
    _ = (2+24/ε)^2*(L^(1-ε/2)*(L^(ε/12))^2) := by ring
    _ = _ := by rw [he]

/-- In a logarithmic modulus range the real-zero gap times L exceeds an
explicit positive multiple of L^(ε/3), uniformly over all inducing conductors. -/
theorem logPowerConductorGap_le_real_zero_distance {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hr : IsReal χ) (hn : χ ≠ 1) {β L ε : ℝ}
    (hβ : 0 < β) (hz : χ.LFunction (β : ℂ) = 0) (hL : 1 ≤ L) (hε : 0 < ε)
    (hq : (q : ℝ) ≤ L^(2-ε)) :
    logPowerConductorGapConstant ε * L^(ε/3) ≤ (1-β)*L := by
  let f : ℝ := χ.conductor
  let A := 2+24/ε
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : 1 ≤ f := by
    dsimp [f]
    exact_mod_cast (show 1 ≤ χ.conductor from Nat.pos_of_ne_zero χ.conductor_ne_zero)
  have hfq : f ≤ (q : ℝ) := by
    dsimp [f]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hβ' : β < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  have hl : 0 < Real.log (f+2) := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt f := Real.sqrt_pos.mpr (by linarith)
  have hg := real_zero_conductor_pi_gap hr hn hβ hz
  change Real.pi/(864*Real.sqrt f*(Real.log (f+2))^2) ≤ 1-β at hg
  have hπ := (div_le_iff₀ (by positivity)).mp hg
  have hden := sqrt_mul_log_sq_le_logPower hf hL hε (hfq.trans hq)
  have hπ' : Real.pi ≤ (1-β)*(864*(A^2*L^(1-ε/3))) :=
    hπ.trans (mul_le_mul_of_nonneg_left
      ((by ring : 864*Real.sqrt f*(Real.log (f+2))^2 = 864*(Real.sqrt f*(Real.log (f+2))^2)).le.trans
        (mul_le_mul_of_nonneg_left hden (by norm_num))) (by linarith))
  have hp : L^(1-ε/3)*L^(ε/3) = L := by
    rw [← Real.rpow_add hL₀,sub_add_cancel,Real.rpow_one]
  change Real.pi/(864*A^2)*L^(ε/3) ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((1-β)*(864*(A^2*L^(1-ε/3))))*L^(ε/3) := mul_le_mul_of_nonneg_right hπ' (by positivity)
    _ = (1-β)*(864*A^2)*(L^(1-ε/3)*L^(ε/3)) := by ring
    _ = _ := by rw [hp]; ring

/-- A positive real zero in the same range contributes at most
x exp(-c(ε)(log x)^(ε/3)), with the displayed arithmetic constant. -/
theorem rpow_real_zero_le_logPower {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (hn : χ ≠ 1) {β x ε : ℝ} (hβ : 0 < β)
    (hz : χ.LFunction (β : ℂ) = 0) (hx : 0 < x) (hl : 1 ≤ Real.log x) (hε : 0 < ε)
    (hq : (q : ℝ) ≤ (Real.log x)^(2-ε)) :
    x^β ≤ x*Real.exp (-(logPowerConductorGapConstant ε)*(Real.log x)^(ε/3)) := by
  have H := logPowerConductorGap_le_real_zero_distance hr hn hβ hz hl hε hq
  rw [Real.rpow_def_of_pos hx]
  calc
    _ ≤ Real.exp (Real.log x+(-(logPowerConductorGapConstant ε)*(Real.log x)^(ε/3))) :=
      Real.exp_le_exp.mpr (by linarith only [H])
    _ = _ := by rw [Real.exp_add,Real.exp_log hx]

end AnalyticNumberTheory.DirichletLFunctions

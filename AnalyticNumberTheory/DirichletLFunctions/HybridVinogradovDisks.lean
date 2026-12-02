import AnalyticNumberTheory.DirichletLFunctions.VinogradovDiskGrowth
import AnalyticNumberTheory.DirichletLFunctions.CharacterLandauDisks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Normalized disks at the hybrid conductor and height scale -/

noncomputable section

open Complex Real Filter
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The hybrid denominator adds log q to the Vinogradov–Korobov height denominator. -/
def dirichletVinogradovDenom (q : ℕ) (T : ℝ) : ℝ := vinogradovKorobovDenom T + Real.log q

private theorem normalized_center_factor {r D l L Q b : ℝ} (hr : 0<r) (hD : 0<D) (hQ : 0≤Q)
    (hb : 0<b) (hl : 1≤l) (hrD : r*D=l) (hDL : D≤L) (hbL : 2/b≤L) :
    2/(b/(D+Q)) ≤ L^2*Real.exp (r*Q) := by
  have hq : Q/D ≤ r*Q := (div_le_iff₀ hD).mpr (by
    have H := le_mul_of_one_le_right hQ hl
    rw [← hrD] at H
    nlinarith only [H])
  have hE : 1+Q/D ≤ Real.exp (r*Q) := by linarith only [hq,Real.add_one_le_exp (r*Q)]
  have hprod : (2/b)*D ≤ L^2 := by simpa only [sq] using mul_le_mul hbL hDL hD.le (hD.le.trans hDL)
  calc
    _ = ((2/b)*D)*(1+Q/D) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul hprod hE (by positivity) (sq_nonneg L)

/-- At every sufficiently large height T and at all levels, the normalized
Landau disk has logarithmic cost at most A r (D(T)+log q). -/
theorem LFunction_vinogradov_hybrid_disks :
    ∃ A : ℝ, 1≤A ∧ ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
      let r := (Real.log (Real.log T)/Real.log T)^(2/3:ℝ)
      0<r ∧ ∀ (q : ℕ) [NeZero q],
        let D := dirichletVinogradovDenom q T
        let h := b/D
        0<D ∧ 0<h ∧ h≤1/4 ∧ h≤r/4 ∧ ∀ (χ : DirichletCharacter ℂ q) (y : ℝ),
          T≤|y| → |y|≤2*T → LFunctionDiskBound χ h y r (Real.exp (A*r*D)) := by
  obtain ⟨K,hK,H⟩ := LFunction_vinogradov_disk_growth
  let A := K+2
  refine ⟨A,by dsimp [A]; linarith,?_⟩
  intro b hb
  have hsmall := Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ)<1)).bound (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/4) (3/2:ℝ)))
  filter_upwards [H,eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (2/b)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (max 1 (4*b)),
    tendsto_vinogradovKorobovDenom.eventually_ge_atTop (4*b),hsmall] with T HG hT hL₀ hl₀ hD₀ hs
  intro r
  let L := Real.log T
  let l := Real.log L
  let D₀ := vinogradovKorobovDenom T
  change max 4 (2/b) ≤ L at hL₀
  change max 1 (4*b) ≤ l at hl₀
  have hL₁ := (le_max_left ..).trans hL₀
  have hl₁ := (le_max_left ..).trans hl₀
  have hlb := (le_max_right ..).trans hl₀
  have hL : 0<L := by linarith
  have hl : 0<l := by linarith
  have hD : 0<D₀ := by change 0<vinogradovKorobovDenom T; linarith
  have hr : 0<r := Real.rpow_pos_of_pos (div_pos hl hL) _
  have hRD : r*D₀=l := by
    change (l/L)^(2/3:ℝ)*(L^(2/3:ℝ)*l^(1/3:ℝ))=l
    rw [Real.div_rpow hl.le hL.le,div_mul_eq_mul_div,←mul_assoc,mul_right_comm,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hL _).ne',←Real.rpow_add hl]
    norm_num
  have hDL : D₀≤L := by
    have hll : l≤L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hll (by norm_num : (0:ℝ)≤1/3))
      (Real.rpow_nonneg hL.le (2/3:ℝ))).trans_eq
    rw [←Real.rpow_add hL,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
  have hr' : r≤1/4 := by
    change ‖l‖≤(1/4:ℝ)^(3/2:ℝ)*‖L^(1:ℝ)‖ at hs
    rw [Real.rpow_one,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg hL.le] at hs
    apply (Real.rpow_le_rpow (div_nonneg hl.le hL.le) ((div_le_iff₀ hL).mpr hs) (by norm_num : (0:ℝ)≤2/3)).trans_eq
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/4),show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]
  refine ⟨hr,?_⟩
  intro q _ D h
  let Q := Real.log (q:ℝ)
  have hQ : 0≤Q := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hd : 0<D := add_pos_of_pos_of_nonneg hD hQ
  have hh : 0<h := div_pos hb hd
  have hdd : D₀≤D := le_add_of_nonneg_right hQ
  have hwidth : h≤r/4 := (div_le_iff₀ hd).mpr (by
    have H' := mul_le_mul_of_nonneg_left hdd hr.le
    linarith only [hlb,hRD,H'])
  have hh' : h≤1/4 := (div_le_iff₀ hd).mpr (by change 4*b≤D₀ at hD₀; linarith)
  refine ⟨hd,hh,hh',hwidth,?_⟩
  intro χ y hy hy'
  have hg : ∀ z : ℂ, 1-r≤z.re → z.re≤2 → 3*T/4≤|z.im| → |z.im|≤3*(3*T/4) →
      ‖χ.LFunction z‖≤Real.exp (r*Q+K*l) := fun z hz _ a c => HG χ z hz a c
  obtain ⟨ha,hn,Hs⟩ := LFunction_disk_bound_of_strip_norm χ hr' hh hh' (by linarith) hy hy' hg
  refine ⟨ha,hn,fun w hw => (Hs w hw).trans ?_⟩
  have hcf := normalized_center_factor hr hD hQ hb hl₁ hRD hDL ((le_max_right ..).trans hL₀)
  change 2/h ≤ L^2*Real.exp (r*Q) at hcf
  apply (mul_le_mul_of_nonneg_left hcf (Real.exp_pos _).le).trans
  have hexp : L^2 = Real.exp (2*l) := by
    simpa only [l,Real.exp_log hL,Nat.cast_ofNat] using (Real.exp_nat_mul l 2).symm
  rw [hexp,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  change r*Q+K*l+(2*l+r*Q) ≤ A*r*(D₀+Q)
  dsimp only [A]
  nlinarith only [hRD,mul_nonneg (show 0≤K by linarith) (mul_nonneg hr.le hQ),congrArg (fun x : ℝ => K*x) hRD]

end AnalyticNumberTheory.DirichletLFunctions

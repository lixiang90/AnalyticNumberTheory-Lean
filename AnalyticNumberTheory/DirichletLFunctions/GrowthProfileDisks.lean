import AnalyticNumberTheory.DirichletLFunctions.PrimitiveGrowthHypotheses
import AnalyticNumberTheory.DirichletLFunctions.CharacterLandauDisks

/-! # Landau disk bounds for a general growth exponent and strip width -/

noncomputable section

open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- General primitive growth bounds control both normalized harmonic disks,
with radius a quarter of the strip width and logarithmic cost at most
eight times the sum of the growth exponent and the width times log(2q). -/
theorem LFunction_disks_of_primitive_strip_growth {φ θ : ℕ → ℝ → ℝ} (H : PrimitiveStripGrowth φ θ) :
    ∃ F₀ : ℝ, 1≤F₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T y : ℝ},
      4≤T → F₀≤φ q (2*T+1) → T≤|y| → |y|≤2*T →
      LFunctionDiskBound χ ((1/6400)/stripGrowthDenom φ θ q T) y (θ q (2*T+1)/4)
        (Real.exp (8*(φ q (2*T+1)+θ q (2*T+1)*Real.log (2*(q:ℝ))))) := by
  obtain ⟨G,hG,HG⟩ := LFunction_bound_of_primitive_strip_growth H
  obtain ⟨K,hK,HK⟩ := H.inv_width_bound
  let F₀ := max 12800 (max G K)
  refine ⟨F₀,(by norm_num : (1:ℝ)≤12800).trans (le_max_left ..),?_⟩
  intro q _ χ T y hT hF₀ hy hy'
  let U := 2*T+1
  let F := φ q U
  let w := θ q U
  let Q := Real.log (2*(q:ℝ))
  let S := F+w*Q
  let D := stripGrowthDenom φ θ q T
  let h := (1/6400)/D
  have hu : 0≤U := by dsimp [U]; linarith
  have hw : 0<w := H.width_pos (NeZero.pos q) hu
  have hw₁ : w≤1 := H.width_le_one (NeZero.pos q) hu
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq' : (0:ℝ)<q := zero_lt_one.trans_le hq
  have hQ : 0≤Q := Real.log_nonneg (by linarith : (1:ℝ)≤2*q)
  have hlog : Real.log q ≤ Q := Real.log_le_log hq' (by linarith)
  have h128 : 12800≤F := (le_max_left ..).trans hF₀
  have hG' : G≤F := (le_max_left G K).trans ((le_max_right ..).trans hF₀)
  have hK' : K≤F := (le_max_right G K).trans ((le_max_right ..).trans hF₀)
  have hF : 1≤F := by linarith only [h128]
  have hS : F≤S := le_add_of_nonneg_right (mul_nonneg hw.le hQ)
  have hden : w*D=S := by change w*(F/w+Q)=F+w*Q; field_simp <;> ring
  have hd' : F≤D := by
    change F≤F/w+Q
    have hf := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right (zero_le_one.trans hF) hw₁)
    linarith only [hf,hQ]
  have hd : 0<D := zero_lt_one.trans_le (hF.trans hd')
  have hh : 0<h := div_pos (by norm_num) hd
  have hh' : h≤1/4 := (div_le_iff₀ hd).mpr (by linarith only [hF,hd'])
  have hx : F≤Real.exp F := by linarith only [Real.add_one_le_exp F]
  have hinv : w⁻¹ ≤ Real.exp (2*F) := by
    apply (HK (NeZero.pos q) hu).trans
    rw [two_mul,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hK'.trans hx) (Real.exp_pos _).le
  have hlogfac : 1+Real.log q ≤ Real.exp (w*Q+2*F) := by
    rw [Real.exp_add]
    apply (add_le_add le_rfl hlog).trans
    calc
      1+Q ≤ Real.exp (w*Q)*w⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ hw]
        nlinarith only [Real.add_one_le_exp (w*Q),hw₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
  have hpower : (q:ℝ)^(w/4) ≤ Real.exp (w*Q) := by
    rw [Real.rpow_def_of_pos hq',Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hw.le,mul_nonneg hw.le hQ]
  have hgrowth (z : ℂ) (hs : 1-w/4≤z.re) (hs' : z.re≤2)
      (ht : T-1≤|z.im|) (ht' : |z.im|≤2*T+1) : ‖χ.LFunction z‖≤Real.exp (4*S) := by
    have h := HG χ z (u:=U) (by linarith : 2≤|z.im|) ht' (by positivity : 0≤w/4) (by change w/4≤w; linarith) hs hs'
    apply h.trans
    have h₁ : G*Real.exp F ≤ Real.exp (2*F) := by
      rw [two_mul,Real.exp_add]; exact mul_le_mul_of_nonneg_right (hG'.trans hx) (Real.exp_pos _).le
    apply (mul_le_mul h₁ (mul_le_mul hpower hlogfac (by linarith only [Real.log_nonneg hq]) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg hq'.le _) (by linarith only [Real.log_nonneg hq])) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    dsimp only [S]
    nlinarith only [mul_nonneg hw.le hQ]
  have hcenter : 2/h ≤ Real.exp (4*S) := by
    have he : 2/h=12800*(S*w⁻¹) := by rw [← hden]; dsimp only [h]; field_simp <;> ring
    have hsx : S≤Real.exp S := by linarith only [Real.add_one_le_exp S]
    rw [he]
    apply (mul_le_mul (h128.trans hx) (mul_le_mul hsx hinv (inv_nonneg.mpr hw.le) (Real.exp_pos _).le)
      (mul_nonneg ((zero_le_one.trans hF).trans hS) (inv_nonneg.mpr hw.le)) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]; linarith only [hS]
  obtain ⟨ha,hn,hbound⟩ := LFunction_disk_bound_of_harmonic_strip χ (by linarith : w/4≤1/4) hh hh' hT hy hy' hgrowth
  refine ⟨ha,hn,fun z hz => (hbound z hz).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hcenter (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]; congr 1; change 4*S+4*S=8*S; ring

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.RealAxisZeroPoles

/-! # An explicit exceptional real-zero interval at a fixed level -/

noncomputable section

open Complex Real Filter
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- As the level grows its double logarithm, including a constant term, is
smaller than any fixed positive multiple of its logarithm. -/
theorem eventually_loglog_level_le_log {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 1 ≤ Real.log (q:ℝ) ∧
      B * (1 + Real.log (Real.log ((q:ℝ)+2))) ≤ ε * Real.log (q:ℝ) := by
  obtain ⟨Y₀, _, H⟩ := loglog_level_le_analytic_conductor hB (half_pos hε)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop Y₀,
    eventually_ge_atTop (4:ℕ)] with q hY hq
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have h := (H q 0 (by simpa using (by linarith : Y₀ ≤ (q:ℝ)*2))).2
  simp only [abs_zero,zero_add,Real.log_mul hqp.ne' (by norm_num : (2:ℝ)≠0)] at h
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤q)
  refine ⟨(Real.le_log_iff_exp_le hqp).mpr (by linarith [Real.exp_one_lt_d9]),?_⟩
  linarith only [h,mul_le_mul_of_nonneg_left h₂ hε.le]

/-- The principal character has no real zero inside the critical strip. -/
theorem principal_LFunction_real_nonzero {q : ℕ} [NeZero q] {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1) :
    (1 : DirichletCharacter ℂ q).LFunction (β:ℂ) ≠ 0 := by
  have h := (LFunction_changeLevel_strip_zero_order (one_dvd q) (1 : DirichletCharacter ℂ 1)
    (s:=(β:ℂ)) h₀ h₁).1
  rw [DirichletCharacter.changeLevel_one, DirichletCharacter.LFunction_modOne_eq] at h
  intro hz
  have hn := (riemannZeta_neg_on_Ioo ⟨h₀,h₁⟩).2
  rw [h.mp hz,zero_re] at hn
  exact (not_lt_of_ge hn) (div_neg_of_pos_of_neg h₀ (by linarith))

/-- For every sufficiently large fixed modulus, among all its real characters
there is at most one real zero in [1-(23/250)/log q,1), counted with
multiplicity. If it exists then its character is nonprincipal and its order
is one. Here 23/250 is strictly greater than 1/11. -/
theorem fixed_level_explicit_exceptional_real_zero :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ {q : ℕ} [NeZero q], Q ≤ q → ∀ {χ ψ : DirichletCharacter ℂ q},
      IsReal χ → IsReal ψ → ∀ {β γ : ℝ},
      1 - (23/250)/Real.log q ≤ β → β < 1 → 1 - (23/250)/Real.log q ≤ γ → γ < 1 →
      χ.LFunction (β:ℂ) = 0 → ψ.LFunction (γ:ℂ) = 0 →
      χ = ψ ∧ β = γ ∧ χ ≠ 1 ∧ analyticOrderNatAt χ.LFunction (β:ℂ) = 1 := by
  obtain ⟨B,hB,H⟩ := real_character_pair_pole_inequality
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (eventually_loglog_level_le_log hB (by norm_num : (0:ℝ)<1/1000))
  refine ⟨max 3 Q,le_max_left ..,?_⟩
  intro q _ hq χ ψ hrχ hrψ β γ hb hb' hg hg' hz hw
  let L := Real.log (q:ℝ)
  let c : ℝ := 23/250
  let σ := 1 + 1/L
  have ⟨hL,herr⟩ := hQ q ((le_max_right ..).trans hq)
  change 1 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hc : c/L < 1 := (div_lt_iff₀ hLp).mpr (by dsimp [c]; linarith)
  change 1-c/L ≤ β at hb
  change 1-c/L ≤ γ at hg
  have hβ : 0 < β := by linarith
  have hγ : 0 < γ := by linarith
  have hnχ : χ ≠ 1 := fun he => principal_LFunction_real_nonzero hβ hb' (he ▸ hz)
  have hnψ : ψ ≠ 1 := fun he => principal_LFunction_real_nonzero hγ hg' (he ▸ hw)
  have hσ : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hLp]
  have hσ' : σ ≤ 2 := by
    have h : 1/L ≤ 1 := (div_le_iff₀ hLp).mpr (by linarith)
    dsimp only [σ]; linarith
  have hdist (x : ℝ) (hx : 1-c/L ≤ x) (hx' : x < 1) :
      L/(1+c) ≤ realAxisZeroPole σ (x:ℂ) := by
    have hp : 0 < σ-x := by linarith
    have hd : σ-x ≤ (1+c)/L := by rw [add_div]; dsimp only [σ]; linarith only [hx]
    have he : realAxisZeroPole σ (x:ℂ) = 1/(σ-x) := by
      rw [realAxisZeroPole,←Complex.ofReal_sub,←Complex.ofReal_inv,Complex.ofReal_re,one_div]
    rw [he]
    calc
      _ = 1/((1+c)/L) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hp hd
  have hid : 1/(σ-1) = L := by simp [σ]
  have hfalse (hm : χ = ψ → (β:ℂ) = (γ:ℂ) → 2 ≤ analyticOrderNatAt χ.LFunction (β:ℂ)) : False := by
    have h := H hrχ hnχ hrψ hnψ (ρ:=(β:ℂ)) (ν:=(γ:ℂ)) ⟨hβ,hb',hz⟩ ⟨hγ,hg',hw⟩ hm hσ hσ'
    rw [hid] at h
    have hcoef : (if χ=ψ then (1:ℝ) else 3) * stechkinLogCoefficient ≤ 3 * (553/2000) := by
      split <;> linarith only [stechkinLogCoefficient_le]
    have hnum : (1 + 3*(553/2000) + 1/1000 : ℝ) * L < L/(1+c) + L/(1+c) := by
      have hn : (1 + 3*(553/2000) + 1/1000 : ℝ) < 1/(1+c)+1/(1+c) := by norm_num [c]
      convert mul_lt_mul_of_pos_right hn hLp using 1 <;> ring
    change B*(1+Real.log (Real.log ((q:ℝ)+2))) ≤ 1/1000*L at herr
    change _ ≤ L + _ * L + _ at h
    linarith only [h,herr,hnum,hdist β hb hb',hdist γ hg hg',mul_le_mul_of_nonneg_right hcoef hLp.le]
  have he : χ=ψ := by by_contra h; exact hfalse (fun e _ => (h e).elim)
  have hev : β=γ := by by_contra h; exact hfalse (fun _ e => (h (Complex.ofReal_injective e)).elim)
  have hless : ¬ 2 ≤ analyticOrderNatAt χ.LFunction (β:ℂ) := fun h => hfalse (fun _ _ => h)
  exact ⟨he,hev,hnχ,by have := one_le_order_LFunction_zero hnχ hz; omega⟩

end AnalyticNumberTheory.DirichletLFunctions

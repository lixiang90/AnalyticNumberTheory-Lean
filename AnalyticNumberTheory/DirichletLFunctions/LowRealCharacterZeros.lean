import AnalyticNumberTheory.DirichletLFunctions.ExplicitExceptionalRealZero

/-! # Real characters and conjugate zeros close to the real axis -/

noncomputable section

open Complex Real Filter
open scoped ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At bounded height the principal L-functions of every level share a
zero-free neighborhood of the one-line, away from the pole. -/
theorem principal_LFunction_bounded_height_zero_free (T : ℝ) (hT : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ),
      |s.im| ≤ T → 1-δ ≤ s.re → s ≠ 1 → (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
  obtain ⟨b,hb,H⟩ := zeta_zeroFreeRegion
  have hT' : 0 < Real.log (T+2) := Real.log_pos (by linarith)
  let δ := min (1/2 : ℝ) (b/Real.log (T+2))
  refine ⟨δ,lt_min (by norm_num) (div_pos hb hT'),?_⟩
  intro q _ s ht hs hn
  by_cases h : 1 ≤ s.re
  · exact (1 : DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re (.inr hn) h
  have hsp : 0 < s.re := by linarith only [hs,show δ ≤ 1/2 from min_le_left ..]
  have he := (LFunction_changeLevel_strip_zero_order (one_dvd q) (1 : DirichletCharacter ℂ 1)
    hsp (lt_of_not_ge h)).1
  rw [DirichletCharacter.changeLevel_one,DirichletCharacter.LFunction_modOne_eq] at he
  have hl := Real.log_le_log (by positivity : 0 < |s.im|+2) (add_le_add_left ht 2)
  have hd : δ ≤ b/Real.log (|s.im|+2) := (min_le_right ..).trans
    (div_le_div_of_nonneg_left hb.le (Real.log_pos (by linarith [abs_nonneg s.im])) hl)
  exact fun hz => H s hn (by linarith) (he.mp hz)

private theorem scaled_real_axis_pole {L c v : ℝ} (hL : 0 < L) {ρ : ℂ}
    (hr : ρ.re < 1) (hc : 1-c/L ≤ ρ.re) (ht : |ρ.im| ≤ v/L) :
    L / ((1+c)^2 + v^2) ≤ realAxisZeroPole (1+1/L) ρ := by
  let x := (1 + 1/L - ρ.re) * L
  let y := ρ.im * L
  have hid : x = 1 + (1-ρ.re)*L := by dsimp only [x]; field_simp; ring
  have hx : 1 ≤ x := by rw [hid]; linarith [mul_nonneg (sub_nonneg.mpr hr.le) hL.le]
  have hx' : x ≤ 1+c := by
    have h : 1-ρ.re ≤ c/L := by linarith only [hc]
    rw [hid]; linarith only [(le_div_iff₀ hL).mp h]
  have hy : |y| ≤ v := by dsimp only [y]; rw [abs_mul,abs_of_pos hL]; exact (le_div_iff₀ hL).mp ht
  have hxp : 0 < x := by linarith
  have hsum : x^2+y^2 ≤ (1+c)^2 + v^2 := by
    have hys := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hys
    exact add_le_add (pow_le_pow_left₀ hxp.le hx' 2) hys
  have hden : 0 < x^2+y^2 := by positivity
  have h : 1/((1+c)^2+v^2) ≤ x/(x^2+y^2) := div_le_div₀ hxp.le hx hden hsum
  calc
    _ = L*(1/((1+c)^2+v^2)) := by ring
    _ ≤ L*(x/(x^2+y^2)) := mul_le_mul_of_nonneg_left h hL.le
    _ = realAxisZeroPole (1+1/L) ρ := by
      rw [realAxisZeroPole_eq]
      have he : x^2+y^2=((1+1/L-ρ.re)^2+ρ.im^2)*L^2 := by dsimp only [x,y]; ring
      rw [he]; dsimp only [x]; field_simp

/-- For large q every zero of a real character in the rectangle with width
(23/250)/log q and height (3/5)/log q lies on the real axis. This includes
the principal character and characters induced from lower levels. -/
theorem real_character_low_rectangle_zero_is_real :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ {q : ℕ} [NeZero q], Q ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      IsReal χ → ∀ {ρ : ℂ}, ρ ∈ CriticalStripZerosL χ →
      1 - (23/250)/Real.log q ≤ ρ.re → |ρ.im| ≤ (3/5)/Real.log q → ρ.im = 0 := by
  obtain ⟨B,hB,H⟩ := real_character_pair_pole_inequality
  obtain ⟨δ,hδ,Hδ⟩ := principal_LFunction_bounded_height_zero_free 1 zero_le_one
  have htop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hevent := (eventually_loglog_level_le_log hB (by norm_num : (0:ℝ)<1/1000)).and
    (htop.eventually_ge_atTop ((23/250)/δ))
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hevent
  refine ⟨max 3 Q,le_max_left ..,?_⟩
  intro q _ hq χ hr ρ hz hb ht
  obtain ⟨⟨hL,hE⟩,hδL⟩ := hQ q ((le_max_right ..).trans hq)
  let L := Real.log (q:ℝ)
  change 1 ≤ L at hL
  change (23/250)/δ ≤ L at hδL
  have hLp : 0 < L := by linarith
  change 1-(23/250)/L ≤ ρ.re at hb
  change |ρ.im| ≤ (3/5)/L at ht
  by_contra hnon
  have hn : χ ≠ 1 := by
    rintro rfl
    have hc : (23/250)/L ≤ δ := (div_le_iff₀ hLp).mpr (by linarith [(div_le_iff₀ hδ).mp hδL])
    have ht' : |ρ.im| ≤ 1 := ht.trans ((div_le_iff₀ hLp).mpr (by linarith))
    exact Hδ q ρ ht' (by linarith) (fun he => hnon (by simp [he])) hz.2.2
  have hconj : conj ρ ∈ CriticalStripZerosL χ := by
    refine ⟨by simpa using hz.1,by simpa using hz.2.1,?_⟩
    rw [show conj ρ = star ρ from rfl,LFunction_conj_of_isReal hn hr,hz.2.2,star_zero]
  have hne : ρ ≠ conj ρ := by
    intro he
    have := congrArg Complex.im he
    simp only [conj_im] at this
    exact hnon (by linarith)
  let σ := 1+1/L
  have hσ : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hLp]
  have hσ' : σ ≤ 2 := by
    have h : 1/L ≤ 1 := (div_le_iff₀ hLp).mpr (by linarith)
    dsimp only [σ]; linarith
  have hid : 1/(σ-1)=L := by simp [σ]
  have h := H hr hn hr hn hz hconj (fun _ e => (hne e).elim) hσ hσ'
  have heq : realAxisZeroPole σ (conj ρ) = realAxisZeroPole σ ρ := by
    simp only [realAxisZeroPole_eq,conj_re,conj_im,neg_sq]
  rw [heq,hid,ite_eq_left rfl,one_mul] at h
  have hp := scaled_real_axis_pole hLp hz.2.1 hb ht
  change L / ((1+(23/250:ℝ))^2 + (3/5:ℝ)^2) ≤ realAxisZeroPole σ ρ at hp
  have hnum : (1 + 553/2000 + 1/1000 : ℝ) * L <
      2 * (L / ((1+(23/250:ℝ))^2 + (3/5:ℝ)^2)) := by
    norm_num
    linarith only [hLp]
  change B*(1+Real.log (Real.log ((q:ℝ)+2))) ≤ 1/1000*L at hE
  change _ ≤ L + stechkinLogCoefficient*L + _ at h
  linarith only [hp,hE,hnum,h,mul_le_mul_of_nonneg_right stechkinLogCoefficient_le hLp.le]

/-- In the entire low rectangle at a fixed sufficiently large modulus there is
at most one zero across the real characters, counted with analytic order. -/
theorem fixed_level_low_rectangle_unique :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ {q : ℕ} [NeZero q], Q ≤ q → ∀ {χ ψ : DirichletCharacter ℂ q},
      IsReal χ → IsReal ψ → ∀ {ρ ν : ℂ}, ρ ∈ CriticalStripZerosL χ → ν ∈ CriticalStripZerosL ψ →
      1-(23/250)/Real.log q ≤ ρ.re → |ρ.im| ≤ (3/5)/Real.log q →
      1-(23/250)/Real.log q ≤ ν.re → |ν.im| ≤ (3/5)/Real.log q →
      χ = ψ ∧ ρ = ν ∧ ρ.im = 0 ∧ χ ≠ 1 ∧ analyticOrderNatAt χ.LFunction ρ = 1 := by
  obtain ⟨Q,hQ,H⟩ := real_character_low_rectangle_zero_is_real
  obtain ⟨U,_,J⟩ := fixed_level_explicit_exceptional_real_zero
  refine ⟨max Q U,hQ.trans (le_max_left ..),?_⟩
  intro q _ hq χ ψ hrχ hrψ ρ ν hρ hν hb ht hg hu
  have h₁ := H ((le_max_left ..).trans hq) hrχ hρ hb ht
  have h₂ := H ((le_max_left ..).trans hq) hrψ hν hg hu
  have he : (ρ.re:ℂ) = ρ := Complex.ext rfl (by simp [h₁])
  have he' : (ν.re:ℂ) = ν := Complex.ext rfl (by simp [h₂])
  obtain ⟨hχ,hβ,hn,hm⟩ := J ((le_max_right ..).trans hq) hrχ hrψ hb hρ.2.1 hg hν.2.1
    (by simpa only [he] using hρ.2.2) (by simpa only [he'] using hν.2.2)
  exact ⟨hχ,Complex.ext hβ (h₁.trans h₂.symm),h₁,hn,by simpa only [he] using hm⟩

end AnalyticNumberTheory.DirichletLFunctions

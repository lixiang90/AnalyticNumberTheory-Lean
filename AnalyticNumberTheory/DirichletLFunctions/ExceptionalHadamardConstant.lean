import AnalyticNumberTheory.DirichletLFunctions.ExceptionalZeroWindow

/-! # The exceptional contribution to the primitive Hadamard constant -/

noncomputable section

open Complex Real Finset
open scoped ComplexConjugate
namespace AnalyticNumberTheory.DirichletLFunctions

/-- The linear Hadamard constant B of a primitive Dirichlet character is
O(log² q) after removing the term −1/(1−β) of its possible simple real
exceptional zero. The same interval and error constant work at all levels q≥3. -/
theorem hadamard_constant_exceptional_dichotomy :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ {q : ℕ} [NeZero q], 3≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive →
      let δ := a/Real.log (3*(q:ℝ))
      let B := logDeriv (characterXi χ) 0
      ((∀ β : ℝ, 1-δ≤β → β<1 → χ.LFunction (β:ℂ)≠0) ∧ ‖B‖≤C*(Real.log q)^2) ∨
      (∃ β : ℝ, 1-δ≤β ∧ β<1 ∧ IsReal χ ∧ χ.LFunction (β:ℂ)=0 ∧
        analyticOrderNatAt χ.LFunction (β:ℂ)=1 ∧ ‖B+(1-(β:ℂ))⁻¹‖≤C*(Real.log q)^2 ∧
        ∀ γ : ℝ, 1-δ≤γ → γ<1 → χ.LFunction (γ:ℂ)=0 → γ=β) := by
  classical
  obtain ⟨a,ha,ha',HW⟩ := exceptional_zero_window_classification
  obtain ⟨K,hK,HK⟩ := hadamard_constant_near_one_pole_bound
  let C := 2*K*(1+2/a)
  refine ⟨a,C,ha,by dsimp only [C]; positivity,?_⟩
  intro q _ hq χ hp δ B
  let L := Real.log (q:ℝ)
  let S := nearOneZeroWindow χ δ
  let P (ρ : CriticalStripZerosL χ) : ℂ := (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(1-(ρ:ℂ))⁻¹
  have hq' : (3:ℝ)≤q := by exact_mod_cast hq
  have hqpos : (0:ℝ)<q := by linarith
  have hL : 1≤L := (Real.le_log_iff_exp_le hqpos).mpr (by linarith [Real.exp_one_lt_d9])
  have hl₂ : Real.log (2*(q:ℝ))≤2*L := by
    rw [Real.log_mul (by norm_num) hqpos.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤q)]
  have hl₃ : Real.log (3*(q:ℝ))≤2*L := by
    rw [Real.log_mul (by norm_num) hqpos.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<3) hq']
  have h₃ := hL.trans (Real.log_le_log hqpos (show (q:ℝ)≤3*q by linarith))
  have hδ : 0<δ := div_pos ha (zero_lt_one.trans_le h₃)
  have hδ' : δ≤1/2 := (div_le_iff₀ (zero_lt_one.trans_le h₃)).mpr (by linarith only [ha',h₃])
  have hw : 1+δ⁻¹ ≤ (1+2/a)*L := by
    change 1+(a/Real.log (3*(q:ℝ)))⁻¹≤_
    rw [inv_div]; have hh := div_le_div_of_nonneg_right hl₃ ha.le
    calc
      _ ≤ L+(2*L)/a := add_le_add hL hh
      _ = _ := by ring
  have hbound : ‖B+conj (∑ ρ∈S,P ρ)‖≤C*L^2 := by
    apply (HK (by omega : 2≤q) hp hδ).trans
    have h₂ := Real.log_nonneg (show (1:ℝ)≤2*q by linarith)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hw hK.le) hl₂ h₂ (by positivity)).trans_eq
    dsimp only [C]; ring
  obtain ⟨hcard,Hρ⟩ := HW χ
  change S.card≤1 at hcard
  have member {γ : ℝ} (hγ : 1-δ≤γ) (hγ' : γ<1) (hz : χ.LFunction (γ:ℂ)=0) :
      ∃ τ∈S,(τ:ℂ)=(γ:ℂ) := by
    have hg : 0<γ := by linarith only [hγ,hδ']
    exact ⟨⟨(γ:ℂ),hg,hγ',hz⟩,(real_zero_mem_nearOneZeroWindow hg hγ' hz).mpr hγ,rfl⟩
  by_cases hn : S.Nonempty
  · obtain ⟨ρ,hρ⟩ := hn
    obtain ⟨hr,_,hi,hm⟩ := Hρ ρ hρ
    let β := (ρ:ℂ).re
    have he : (ρ:ℂ)=(β:ℂ) := Complex.ext (by simp [β]) (by simpa using hi)
    have hsing : S={ρ} := eq_singleton_iff_unique_mem.mpr ⟨hρ,fun τ hτ => card_le_one.mp hcard τ hτ ρ hρ⟩
    have hpole : conj (∑ τ∈S,P τ)=(1-(β:ℂ))⁻¹ := by
      rw [hsing,sum_singleton]
      dsimp only [P]
      rw [hm,he]
      simp
    rw [hpole] at hbound
    right
    have hg := one_sub_re_le_of_nearOneZeroWindow hρ
    change 1-β≤δ at hg
    refine ⟨β,by linarith,ρ.property.2.1,hr,he ▸ ρ.property.2.2,he ▸ hm,hbound,?_⟩
    intro γ hγ hγ' hz
    obtain ⟨τ,hτ,ht⟩ := member hγ hγ' hz
    have hsame := card_le_one.mp hcard τ hτ ρ hρ
    rw [hsame,he] at ht
    exact (Complex.ofReal_injective ht).symm
  · left
    refine ⟨fun β hβ hβ' hz => ?_,?_⟩
    · obtain ⟨ρ,hρ,_⟩ := member hβ hβ' hz
      exact hn ⟨ρ,hρ⟩
    · simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty,map_zero,add_zero] using hbound

end AnalyticNumberTheory.DirichletLFunctions

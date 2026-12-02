import AnalyticNumberTheory.DirichletLFunctions.FourCharacterProduct
import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters
import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # A common sign point in Goldfeld's argument -/

noncomputable section

open Complex Real Set
namespace AnalyticNumberTheory.DirichletLFunctions

/-- Between a real point and one, absence of any character zero makes the
three real L-values positive and the four-character product nonpositive. -/
theorem fourCharacterLProduct_nonpos_of_nonvanishing
    {m n : ℕ} [NeZero m] [NeZero n] {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}
    (hrχ : IsReal χ) (hnχ : χ≠1) (hrψ : IsReal ψ) (hnψ : ψ≠1)
    (hnη : characterProduct ℂ m n (χ,ψ)≠1) {β : ℝ} (hβ : 0<β) (hβ' : β<1)
    (H : ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), IsReal ξ → ξ≠1 →
      ∀ σ∈Icc β 1, ξ.LFunction (σ:ℂ)≠0) :
    (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 := by
  let η := characterProduct ℂ m n (χ,ψ)
  have hrη := isReal_characterProduct hrχ hrψ
  have hχ := LFunction_pos_of_nonvanishing_to_one hnχ hrχ hβ'.le (H χ hrχ hnχ)
  have hψ := LFunction_pos_of_nonvanishing_to_one hnψ hrψ hβ'.le (H ψ hrψ hnψ)
  have hη := LFunction_pos_of_nonvanishing_to_one hnη hrη hβ'.le (H η hrη hnη)
  obtain ⟨hi,hz⟩ := riemannZeta_neg_on_Ioo ⟨hβ,hβ'⟩
  have hz' := hz.trans (div_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))
  change (riemannZeta (β:ℂ)*(χ.LFunction (β:ℂ)*ψ.LFunction (β:ℂ)*η.LFunction (β:ℂ))).re≤0
  simp only [Complex.mul_re,Complex.mul_im,hi,LFunction_real_im_zero hnχ hrχ β,
    LFunction_real_im_zero hnψ hrψ β,LFunction_real_im_zero hnη hrη β,mul_zero,zero_mul,sub_zero,add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hz' (mul_nonneg (mul_nonneg hχ.le hψ.le) hη.le)

/-- Given ε>0, one can choose a primitive real nonprincipal character χ
and a single β in (1−ε,1) such that its four-character product with every
other primitive real nonprincipal character is nonpositive at β. -/
theorem goldfeld_common_sign_point {ε : ℝ} (hε : 0<ε) :
    ∃ (m : ℕ) (_ : NeZero m), 3≤m ∧ ∃ χ : DirichletCharacter ℂ m,
      χ.IsPrimitive ∧ IsReal χ ∧ χ≠1 ∧ ∃ β : ℝ, 0<β ∧ 1-ε<β ∧ β<1 ∧
        ∀ {n : ℕ} [NeZero n] {ψ : DirichletCharacter ℂ n}, ψ.IsPrimitive → IsReal ψ → ψ≠1 →
          (⟨m,χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)≠⟨n,ψ⟩ → (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 := by
  let δ := min ε (1/4)
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hδε : δ≤ε := min_le_left ..
  have hδ' : δ≤1/4 := min_le_right ..
  by_cases HE : ∃ (q : ℕ) (_ : NeZero q) (ξ : DirichletCharacter ℂ q), IsReal ξ ∧ ξ≠1 ∧
      ∃ u : ℝ, 1-δ<u ∧ u<1 ∧ ξ.LFunction (u:ℂ)=0
  · obtain ⟨q,inst,ξ,hr,hn,u,hu,hu',hz⟩ := HE
    let _ := neZero_conductor ξ
    have hd := three_le_conductor_of_ne_one hn
    have h₀ : 0<u := by linarith only [hu,hδ']
    have hp := ξ.primitiveCharacter_isPrimitive
    have hr' := (isReal_primitiveCharacter_iff ξ).mpr hr
    have hn' := isPrimitive_ne_one hp (by omega)
    have HH := (LFunction_changeLevel_strip_zero_order ξ.conductor_dvd_level ξ.primitiveCharacter
      (s:=(u:ℂ)) h₀ hu').1
    rw [ξ.changeLevel_primitiveCharacter] at HH
    refine ⟨ξ.conductor,inferInstance,hd,ξ.primitiveCharacter,hp,hr',hn',u,h₀,by linarith,hu',?_⟩
    intro n _ ψ _ _ _ _
    simp [fourCharacterLProduct,HH.mp hz]
  · let β := 1-δ/2
    have hβ : 0<β := by dsimp only [β]; linarith
    have hβ' : β<1 := by dsimp only [β]; linarith
    have H {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (hr : IsReal ξ) (hn : ξ≠1)
        (σ : ℝ) (hσ : σ∈Icc β 1) : ξ.LFunction (σ:ℂ)≠0 := by
      intro hz
      rcases lt_or_eq_of_le hσ.2 with hlt|rfl
      · exact HE ⟨q,inferInstance,ξ,hr,hn,σ,by dsimp only [β] at hσ; linarith [hσ.1],hlt,hz⟩
      · exact ξ.LFunction_ne_zero_of_one_le_re (.inl hn) (by simp) hz
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨hr,hp⟩ := legendreCharacter_real_primitive (p:=3) (by decide)
    have hn := isPrimitive_ne_one hp (by norm_num)
    refine ⟨3,inferInstance,by norm_num,legendreCharacter 3,hp,hr,hn,β,hβ,by dsimp only [β]; linarith,hβ',?_⟩
    intro n _ ψ hpψ hrψ hnψ hne
    have hη := (changeLevel_ne_one_of_distinct_primitive hp hpψ hr hn hnψ hne).2.2
    exact fourCharacterLProduct_nonpos_of_nonvanishing hr hn hrψ hnψ hη hβ hβ' H

end AnalyticNumberTheory.DirichletLFunctions

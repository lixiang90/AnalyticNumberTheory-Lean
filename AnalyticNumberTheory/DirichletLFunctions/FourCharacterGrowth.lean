import AnalyticNumberTheory.DirichletLFunctions.FourCharacterProduct
import AnalyticNumberTheory.DirichletLFunctions.HalfPlaneConvexityEnvelope

/-! # Conductor and height growth of the four-character product -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- When all three character factors are nonprincipal, F is bounded by
Cε (mn)^(1+ε) (|t|+2)^3 on the entire imaginary axis and uniformly in the
right half-plane at height at least four. The two moduli may have common factors. -/
theorem fourCharacterLProduct_growth {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℝ, 0<B ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}, χ≠1 → ψ≠1 →
      characterProduct ℂ m n (χ,ψ)≠1 → ∀ {s : ℂ}, 0≤s.re → (4≤|s.im| ∨ s.re=0) →
      ‖fourCharacterLProduct χ ψ s‖ ≤ B*((m:ℝ)*n)^(1+ε)*(|s.im|+2)^3 := by
  let δ := min (ε/2) (1/4)
  let e := 1/2+δ
  have hδ : 0<δ := lt_min (half_pos hε) (by norm_num)
  have hδ₁ : δ≤ε/2 := min_le_left ..
  have hδ₂ : δ≤1/4 := min_le_right ..
  obtain ⟨C,hC,H⟩ := norm_LFunction_nonnegative_halfplane_envelope hδ
  refine ⟨C^4,by positivity,?_⟩
  intro m n _ _ χ ψ hχ hψ hη s hσ hs
  let U := |s.im|+2
  let Q := (m:ℝ)*n
  have hU : 1≤U := by dsimp [U]; linarith [abs_nonneg s.im]
  have hQ : 1≤Q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos m) (by exact_mod_cast NeZero.pos n)
  have he (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q) (hh : ξ≠1 ∨ q=1) :
      ‖ξ.LFunction s‖ ≤ C*(q:ℝ)^e*U^e := by
    have hh' := H ξ hσ (hs.imp_right fun h => ⟨h,hh⟩)
    simpa only [U,e,Real.mul_rpow (Nat.cast_nonneg q) (by positivity : 0≤|s.im|+2),mul_assoc] using hh'
  have hz : ‖riemannZeta s‖≤C*U^e := by simpa using he 1 1 (Or.inr rfl)
  have hm := he m χ (Or.inl hχ)
  have hn := he n ψ (Or.inl hψ)
  have hp := he (m*n) (characterProduct ℂ m n (χ,ψ)) (Or.inl hη)
  rw [Nat.cast_mul] at hp
  have hw : (Q^e)^2 ≤ Q^(1+ε) := by
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hQ)]
    apply Real.rpow_le_rpow_of_exponent_le hQ
    dsimp [e]; norm_num; linarith
  have ht : (U^e)^4 ≤ U^3 := by
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hU),←Real.rpow_natCast U 3]
    apply Real.rpow_le_rpow_of_exponent_le hU
    dsimp [e]; norm_num; linarith
  change ‖riemannZeta s*(χ.LFunction s*ψ.LFunction s*(characterProduct ℂ m n (χ,ψ)).LFunction s)‖ ≤ C^4*Q^(1+ε)*U^3
  simp only [norm_mul]
  calc _ ≤ (C*U^e)*((C*(m:ℝ)^e*U^e)*(C*(n:ℝ)^e*U^e)*(C*Q^e*U^e)) := by gcongr
       _ = C^4*(Q^e)^2*(U^e)^4 := by
         dsimp only [Q]; rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; ring
       _ ≤ _ := by gcongr

end AnalyticNumberTheory.DirichletLFunctions

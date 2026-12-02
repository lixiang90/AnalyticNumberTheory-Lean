import AnalyticNumberTheory.DirichletLFunctions.GoldfeldResidueLowerBound

/-! # A residue bound for every character sharing one sign point -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- Fix the first real character and a real point β in [1/2,1). Among the
characters satisfying the sign condition at that point, n^(4(1−β)) λ has a
positive uniform lower bound. This step uses only the large-power cutoff. -/
theorem goldfeld_family_residue_lower {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ≠1) (hrχ : IsReal χ) {β : ℝ} (hβ : 1/2≤β) (hβ' : β<1) :
    ∃ B : ℝ, 0<B ∧ ∀ {n : ℕ} [NeZero n] {ψ : DirichletCharacter ℂ n},
      ψ≠1 → IsReal ψ → characterProduct ℂ m n (χ,ψ)≠1 → (fourCharacterLProduct χ ψ (β:ℂ)).re≤0 →
      B≤(fourCharacterResidue χ ψ).re*(n:ℝ)^(4*(1-β)) := by
  obtain ⟨A,hA,H⟩ := goldfeld_residue_lower_of_large_power (ε:=1) (by norm_num)
  let p := 1-β
  have hp : 0<p := sub_pos.mpr hβ'
  let D := max 2 (A*(m:ℝ)^2/p)
  have hD : 0<D := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)
  refine ⟨p/(32*D^(2*p)),by positivity,?_⟩
  intro n _ ψ hψ hrψ hη hsign
  have hn : (1:ℝ)≤n := by exact_mod_cast NeZero.pos n
  let y := D*(n:ℝ)^2
  let x := y^2
  have hy : 2≤y := (le_max_left ..).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ hn))
  have hy₀ : 0<y := by linarith
  have hx : 2≤x := by dsimp only [x]; nlinarith only [hy,sq_nonneg (y-2)]
  have hsize : A*((m:ℝ)*n)^(1+(1:ℝ))/(1-β)≤x^β := by
    calc
      _ = (A*(m:ℝ)^2/p)*(n:ℝ)^2 := by dsimp only [p]; norm_num [Real.rpow_two]; ring
      _ ≤ y := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
      _ = x^(1/2:ℝ) := by rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hy₀.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ
  have h := H hχ hrχ hψ hrψ hη hβ hβ' hx hsign hsize
  have hxpow : x^p=D^(2*p)*(n:ℝ)^(4*p) := by
    dsimp only [x]
    rw [←Real.rpow_natCast_mul hy₀.le]
    dsimp only [y]
    rw [Real.mul_rpow hD.le (sq_nonneg _),←Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(2*p)=4*p by ring]
  change 1/32≤(fourCharacterResidue χ ψ).re*x^p/p at h
  rw [hxpow,le_div_iff₀ hp] at h
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hD _))).mpr
  change p≤(fourCharacterResidue χ ψ).re*(n:ℝ)^(4*p)*(32*D^(2*p))
  linarith only [h]

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.GoldfeldResidueFamily

/-! # Siegel's lower bound from Goldfeld's quartic Riesz integral -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

private theorem product_value_upper {m n : ℕ} [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hχ : χ≠1) (hrχ : IsReal χ)
    (hψ : ψ≠1) (hrψ : IsReal ψ) (hη : characterProduct ℂ m n (χ,ψ)≠1) {u : ℝ} (hu : 0<u) :
    (fourCharacterResidue χ ψ).re ≤ ((χ.LFunction 1).re*(1+1/u)*(m:ℝ)^u)*
      (ψ.LFunction 1).re*(n:ℝ)^u := by
  let η := characterProduct ℂ m n (χ,ψ)
  have hmn : (1:ℝ)≤(m:ℝ)*n := one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos m) (by exact_mod_cast NeZero.pos n)
  have he := (Complex.re_le_norm (η.LFunction 1)).trans (norm_LFunction_one_le_log_add_one hη)
  rw [Nat.cast_mul] at he
  have hη' : (η.LFunction 1).re ≤ (1+1/u)*((m:ℝ)*n)^u := by
    have hl := Real.log_le_rpow_div (zero_le_one.trans hmn) hu
    have h₁ := Real.one_le_rpow hmn hu.le
    calc _ ≤ Real.log ((m:ℝ)*n)+1 := he
         _ ≤ ((m:ℝ)*n)^u/u+((m:ℝ)*n)^u := add_le_add hl h₁
         _ = _ := by ring
  obtain ⟨hr,_⟩ := fourCharacterResidue_real hχ hrχ hψ hrψ hη
  rw [hr,ofReal_re]
  have hh := mul_le_mul_of_nonneg_left hη' (mul_nonneg (LFunction_one_pos_of_isReal hχ hrχ).le (LFunction_one_pos_of_isReal hψ hrψ).le)
  rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] at hh
  exact hh.trans_eq (by ring)

/-- Goldfeld's proof of Siegel's theorem for real primitive characters.
The common sign point is chosen first. The large-power cutoff then yields a
uniform residue estimate without using an arithmetic lower bound at one. -/
theorem siegel_lower_bound_via_goldfeld {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ {n : ℕ} [NeZero n] {ψ : DirichletCharacter ℂ n},
      ψ.IsPrimitive → IsReal ψ → ψ≠1 → c*(n:ℝ)^(-ε)≤(ψ.LFunction 1).re := by
  let δ := min (ε/8) (1/4)
  let u := ε/2
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hu : 0<u := half_pos hε
  obtain ⟨m,inst,_,χ,hprim,hrχ,hχ,β,_,hnear,hβ',hsign⟩ := goldfeld_common_sign_point hδ
  have hβ : 1/2≤β := by linarith only [hnear,show δ≤1/4 from min_le_right ..]
  let p := 1-β
  have hpu : u+4*p≤ε := by dsimp only [p,u]; linarith only [hnear,show δ≤ε/8 from min_le_left ..]
  obtain ⟨B,hB,HB⟩ := goldfeld_family_residue_lower hχ hrχ hβ hβ'
  let M := (χ.LFunction 1).re*(1+1/u)*(m:ℝ)^u
  have hχpos := LFunction_one_pos_of_isReal hχ hrχ
  have hM : 0<M := mul_pos (mul_pos hχpos (by positivity)) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos m)) _)
  refine ⟨min (B/M) (χ.LFunction 1).re,lt_min (div_pos hB hM) hχpos,?_⟩
  intro n _ ψ hprim' hrψ hψ
  have hn : (1:ℝ)≤n := by exact_mod_cast NeZero.pos n
  have hn₀ := zero_lt_one.trans_le hn
  have hψpos := LFunction_one_pos_of_isReal hψ hrψ
  by_cases heq : (⟨m,χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)=⟨n,ψ⟩
  · have he := congrArg Sigma.fst heq
    change m=n at he
    subst n
    have he' : χ=ψ := eq_of_heq (Sigma.ext_iff.mp heq).2
    subst ψ
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg hn₀.le _)).trans
    exact mul_le_of_le_one_right hχpos.le (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hε.le))
  have hη := (changeLevel_ne_one_of_distinct_primitive hprim hprim' hrχ hχ hψ heq).2.2
  have hb := HB hψ hrψ hη (hsign hprim' hrψ hψ heq)
  have hv := product_value_upper hχ hrχ hψ hrψ hη hu
  have htotal : B≤M*(ψ.LFunction 1).re*(n:ℝ)^ε := by
    calc
      _ ≤ (fourCharacterResidue χ ψ).re*(n:ℝ)^(4*p) := hb
      _ ≤ (M*(ψ.LFunction 1).re*(n:ℝ)^u)*(n:ℝ)^(4*p) :=
        mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hn₀.le _)
      _ = M*(ψ.LFunction 1).re*(n:ℝ)^(u+4*p) := by rw [Real.rpow_add hn₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hpu) (mul_nonneg hM.le hψpos.le)
  rw [Real.rpow_neg hn₀.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hn₀ ε)]
  apply (min_le_left ..).trans
  apply (div_le_iff₀ hM).mpr
  linear_combination htotal

end AnalyticNumberTheory.DirichletLFunctions

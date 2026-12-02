import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation

/-! # Lower bounds for the missing Euler factors at one -/

noncomputable section
open Complex Real Finset
namespace AnalyticNumberTheory.DirichletLFunctions

/-- Changing from level d to q introduces only primes dividing the quotient q/d.
Primes already dividing d have trivial missing factor. -/
theorem LFunction_changeLevel_eq_quotient {d q : ℕ} [NeZero d] [NeZero q] (hd : d∣q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : χ≠1 ∨ s≠1) :
    (χ.changeLevel hd).LFunction s=χ.LFunction s*∏ p∈(q/d).primeFactors,(1-χ p*(p:ℂ)^(-s)) := by
  obtain ⟨k,rfl⟩ := hd
  have hk := (mul_ne_zero_iff.mp (NeZero.ne (d*k))).2
  rw [LFunction_changeLevel_eq _ χ hs,Nat.mul_div_cancel_left k (NeZero.pos d),Nat.primeFactors_mul (NeZero.ne d) hk]
  congr 1
  symm
  apply prod_subset subset_union_right
  intro p hp hpk
  have hpd := (mem_union.mp hp).resolve_right hpk
  have hz : χ p=0 := by
    rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime]
    exact (Nat.prime_of_mem_primeFactors hpd).coprime_iff_not_dvd.not.mpr (not_not.mpr (Nat.dvd_of_mem_primeFactors hpd))
  simp [hz]

/-- A square root of the level quotient compensates for all missing Euler
factors at one except for the possible factor 1/√2 at the prime two. -/
theorem sqrt_mul_euler_factors_lower {k : ℕ} (hk : 0<k) (a : ℕ→ℂ) (ha : ∀ p : ℕ, ‖a p‖≤1) :
    (Real.sqrt 2)⁻¹ ≤ Real.sqrt k*‖∏ p∈k.primeFactors,(1-a p*(p:ℂ)⁻¹)‖ := by
  let F (p : ℕ) := ‖1-a p*(p:ℂ)⁻¹‖
  have hc (p : ℕ) : 1-(p:ℝ)⁻¹≤F p := by
    have h := norm_sub_norm_le (1:ℂ) (a p*(p:ℂ)⁻¹)
    simp only [norm_one,norm_mul,norm_inv,Complex.norm_natCast] at h
    exact (sub_le_sub_left (mul_le_of_le_one_left (by positivity) (ha p)) 1).trans h
  have hl (p : ℕ) (hm : p∈k.primeFactors) :
      (if p=2 then (Real.sqrt 2)⁻¹ else 1)≤Real.sqrt p*F p := by
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hp : (0:ℝ)<p := Nat.cast_pos.mpr hpr.pos
    have hs := Real.sqrt_pos.mpr hp
    have he : Real.sqrt p*(1-(p:ℝ)⁻¹)=((p:ℝ)-1)/Real.sqrt p := by
      apply (eq_div_iff hs.ne').mpr
      rw [mul_right_comm,Real.mul_self_sqrt hp.le]
      field_simp [hp.ne']
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc p) hs.le)
    rw [he]
    split_ifs with h
    · subst p; norm_num [div_eq_mul_inv]
    · have hp₃ : (3:ℝ)≤p := by exact_mod_cast (show 3≤p by have := hpr.two_le; omega)
      rw [le_div_iff₀ hs,one_mul]
      apply (Real.sqrt_le_iff).mpr
      constructor
      · linarith
      · nlinarith only [sq_nonneg ((p:ℝ)-3),hp₃]
  have H := Finset.prod_le_prod₀ (s:=k.primeFactors)
    (f:=fun p : ℕ => if p=2 then (Real.sqrt 2)⁻¹ else 1) (fun p _ => by split_ifs <;> positivity) hl
  rw [Finset.prod_ite_eq',Finset.prod_mul_distrib,←Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p)] at H
  have hrad : (∏p∈k.primeFactors,(p:ℝ)) ≤ k := by
    rw [←Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
  have h₂ : (Real.sqrt 2)⁻¹≤1 := inv_le_one_of_one_le₀ (by norm_num [Real.one_le_sqrt])
  calc
    _ ≤ (if 2∈k.primeFactors then (Real.sqrt 2)⁻¹ else 1) := by split_ifs <;> first | rfl | exact h₂
    _ ≤ _ := H
    _ ≤ _ := by rw [norm_prod]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrad) (prod_nonneg fun _ _ => norm_nonneg _)

/-- The square-root-normalized value of an L-function at one decreases by at
most a factor √2 under any change of level. The character may be complex. -/
theorem norm_LFunction_changeLevel_one_lower {d q : ℕ} [NeZero d] [NeZero q] (hd : d∣q)
    {χ : DirichletCharacter ℂ d} (hn : χ≠1) :
    Real.sqrt d*‖χ.LFunction 1‖≤Real.sqrt 2*Real.sqrt q*‖(χ.changeLevel hd).LFunction 1‖ := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0<k := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (NeZero.ne (d*k))).2
  have h := sqrt_mul_euler_factors_lower hk (fun p => χ p) (fun p => χ.norm_le_one _)
  have h₂ := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  rw [LFunction_changeLevel_eq_quotient _ χ (Or.inl hn),Nat.mul_div_cancel_left k (NeZero.pos d),Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg d),norm_mul]
  simp_rw [Complex.cpow_neg_one]
  have H := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (norm_nonneg (χ.LFunction 1))) h₂.le)
  calc _ = (Real.sqrt d*‖χ.LFunction 1‖*Real.sqrt 2)*(Real.sqrt 2)⁻¹ := by field_simp [h₂.ne']
       _ ≤ _ := H
       _ = _ := by ring

end AnalyticNumberTheory.DirichletLFunctions

import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # Nonnegative trigonometric polynomials applied to Euler logarithmic derivatives -/

noncomputable section

open Complex Real Finset
open scoped ArithmeticFunction

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Every finite trigonometric polynomial nonnegative on the unit circle gives a
nonnegative combination of real logarithmic derivatives at character powers and
harmonic multiples of a common height. The constant term uses the principal
character of the same modulus, including its omitted Euler factors. -/
theorem trigonometric_neg_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1<σ) (t : ℝ) (K : Finset ℕ) (a : ℕ→ℝ)
    (ha : ∀ z : ℂ, ‖z‖=1 → 0≤∑ k∈K, a k*(z^k).re) :
    0≤∑ k∈K, a k*(-(logDeriv (χ^k).LFunction ((σ:ℂ)+(((k:ℝ)*t:ℝ):ℂ)*I)).re) := by
  let v (k : ℕ) : ℂ := (σ:ℂ)+(((k:ℝ)*t:ℝ):ℂ)*I
  let b (k n : ℕ) := (LSeries.term (fun m : ℕ => (χ^k) m*(Λ m:ℂ)) (v k) n).re
  have hsum (k : ℕ) : HasSum (b k) (-(logDeriv (χ^k).LFunction (v k)).re) := by
    obtain ⟨h,he⟩ := neg_logDeriv_LFunction_eq_LSeries (χ^k) (s:=v k) (by simpa [v] using hσ)
    rw [neg_div,←logDeriv_apply] at he
    rw [←neg_re,he]
    exact Complex.reCLM.hasSum h.hasSum
  have h := hasSum_sum (s:=K) fun k _ => (hsum k).mul_left (a k)
  refine (h.tsum_eq ▸ tsum_nonneg fun n => ?_)
  change 0≤∑ k∈K, a k*b k n
  rcases eq_or_ne n 0 with rfl|hn
  · simp [b]
  by_cases hc : n.Coprime q
  · have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
    let z : ℂ := χ n*(n:ℂ)^(-(t:ℂ)*I)
    let M := Λ n*(n:ℝ)^(-σ)
    have hz : ‖z‖=1 := by
      rw [show ‖z‖=‖χ n‖*‖(n:ℂ)^(-(t:ℂ)*I)‖ from norm_mul ..,norm_char_eq_one_of_coprime χ hc,
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
    have hterm (k : ℕ) : b k n=M*(z^k).re := by
      have hzpow : (χ^k) n=(χ n)^k := by
        obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hc
        rw [←hu,MulChar.pow_apply_coe]
      have heq : -(v k)=(-(σ:ℂ))+(k:ℂ)*(-(t:ℂ)*I) := by dsimp [v]; push_cast; ring
      have hreal : (n:ℂ)^(-(σ:ℂ))=(((n:ℝ)^(-σ):ℝ):ℂ) := by
        rw [←Complex.ofReal_natCast,←Complex.ofReal_neg,Complex.ofReal_cpow hn₀.le]
      dsimp only [b]
      rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,←Complex.cpow_neg,heq,Complex.cpow_add _ _ hn',
        Complex.cpow_nat_mul,hreal,hzpow,←Complex.re_ofReal_mul]
      congr 1
      dsimp only [z,M]
      push_cast
      ring
    simp_rw [hterm]
    rw [show (∑ k∈K, a k*(M*(z^k).re))=M*∑ k∈K, a k*(z^k).re by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn₀.le _)) (ha z hz)
  · have hz (k : ℕ) : (χ^k) n=0 := (char_nat_eq_zero_iff_not_coprime (χ^k) n).mpr hc
    simp [b,LSeries.term_of_ne_zero hn,hz]

set_option maxHeartbeats 600000 in
/-- The square (1+√2 cos θ)² yields the weights 2, 2√2, 1. -/
theorem two_sqrt_eight_one_neg_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1<σ) (t : ℝ) :
    0≤2*(-(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re)+
      (2*Real.sqrt 2)*(-(logDeriv χ.LFunction ((σ:ℂ)+(t:ℂ)*I)).re)+
      (-(logDeriv (χ^2).LFunction ((σ:ℂ)+((2*t:ℝ):ℂ)*I)).re) := by
  let a : ℕ→ℝ := fun k => if k=0 then 2 else if k=1 then 2*Real.sqrt 2 else 1
  have ha (z : ℂ) (hz : ‖z‖=1) : 0≤∑ k∈range 3, a k*(z^k).re := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,hz,one_pow,←sq,←sq] at h
    have hre : (z^2).re=2*z.re^2-1 := by rw [sq,Complex.mul_re]; linarith
    have he : (1+Real.sqrt 2*z.re)^2=1+2*Real.sqrt 2*z.re+2*z.re^2 := by
      rw [add_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      ring
    norm_num [Finset.sum_range_succ,a,hre]
    linarith only [sq_nonneg (1+Real.sqrt 2*z.re),he]
  have h := trigonometric_neg_logDeriv_nonneg χ hσ t (range 3) a ha
  let D (k : ℕ) := -(logDeriv (χ^k).LFunction ((σ:ℂ)+(((k:ℝ)*t:ℝ):ℂ)*I)).re
  change 0≤∑ k∈range 3, a k*D k at h
  have hsum : (∑ k∈range 3, a k*D k)=2*D 0+(2*Real.sqrt 2)*D 1+D 2 := by
    norm_num [Finset.sum_range_succ,a]
  rw [hsum] at h
  have h₀ : D 0= -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re := by
    simp only [D,pow_zero,Nat.cast_zero,zero_mul,Complex.ofReal_zero,add_zero]
  have h₁ : D 1= -(logDeriv χ.LFunction ((σ:ℂ)+(t:ℂ)*I)).re := by
    simp only [D,pow_one,Nat.cast_one,one_mul]
  have h₂ : D 2= -(logDeriv (χ^2).LFunction ((σ:ℂ)+((2*t:ℝ):ℂ)*I)).re := by
    simp only [D,Nat.cast_ofNat]
  rw [h₀,h₁,h₂] at h
  exact h

end AnalyticNumberTheory.DirichletLFunctions

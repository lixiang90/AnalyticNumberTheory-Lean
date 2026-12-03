import AnalyticNumberTheory.DirichletLFunctions.IntervalPerronProducts
import AnalyticNumberTheory.DirichletSeries.Operations

/-! # Products of interval polynomials and their restricted Dirichlet convolution -/

noncomputable section
open Finset Complex
namespace AnalyticNumberTheory.DirichletLFunctions

set_option maxHeartbeats 600000 in
/-- Multiplying short polynomials with different coefficients and endpoints
keeps the character fixed and restricts both divisors in the convolution.
The resulting polynomial has length U V. -/
theorem intervalCharacterPolynomial_product {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℕ → ℂ) (U V : ℕ) (s : ℂ) :
    intervalCharacterPolynomial χ a 0 U s * intervalCharacterPolynomial χ b 0 V s =
      intervalCharacterPolynomial χ (fun k => ∑ p ∈ k.divisorsAntidiagonal.filter
        (fun p => p.1 ≤ U ∧ p.2 ≤ V), a p.1*b p.2) 0 (U*V) s := by
  let S := Ioc 0 U ×ˢ Ioc 0 V
  let F (n : ℕ) := χ n*(n : ℂ)^(-s)
  have hmap (p : ℕ × ℕ) (hp : p ∈ S) : p.1*p.2 ∈ Ioc 0 (U*V) := by
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1,
      Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2⟩
  have hfiber (k : ℕ) (hk : k ∈ Ioc 0 (U*V)) : S.filter (fun p => p.1*p.2=k) =
      k.divisorsAntidiagonal.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V) := by
    ext p
    simp only [S,mem_filter,mem_product,mem_Ioc,Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨hm,hn⟩,he⟩
      exact ⟨⟨he,(mem_Ioc.mp hk).1.ne'⟩,hm.2,hn.2⟩
    · rintro ⟨⟨he,hk₀⟩,hm,hn⟩
      have hpos : 0 < p.1*p.2 := he ▸ (mem_Ioc.mp hk).1
      exact ⟨⟨⟨Nat.pos_of_mul_pos_right hpos,hm⟩,⟨Nat.pos_of_mul_pos_left hpos,hn⟩⟩,he⟩
  have hmul (m n : ℕ) : F m*F n=F (m*n) := by
    simp only [F,Nat.cast_mul,map_mul,Complex.natCast_mul_natCast_cpow];ring
  simp only [intervalCharacterPolynomial,mul_assoc]
  change (∑ m ∈ Ioc 0 U, a m*F m)*(∑ n ∈ Ioc 0 V, b n*F n) =
    ∑ k ∈ Ioc 0 (U*V), (∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1 ≤ U ∧ p.2 ≤ V), a p.1*b p.2)*F k
  rw [sum_mul];simp_rw [mul_sum]
  rw [←sum_product',←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro k hk
  rw [←hfiber k hk,sum_mul]
  apply sum_congr rfl
  intro p hp
  have he := (mem_filter.mp hp).2
  calc _ = (a p.1*b p.2)*(F p.1*F p.2) := by ring
       _ = _ := by rw [hmul,he]

end AnalyticNumberTheory.DirichletLFunctions

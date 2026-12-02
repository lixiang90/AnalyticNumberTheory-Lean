import AnalyticNumberTheory.DirichletLFunctions.PrimitiveConductorSums

/-! # Orthogonality restricted to primitive Dirichlet characters

Möbius inversion over divisors isolates the primitive characters from complete
character orthogonality. The resulting sum only involves divisors of the level
which also divide the difference of the two arguments.
-/

noncomputable section

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The sum of χ(a) times the conjugate of χ(b) over primitive characters of modulus q. -/
def primitiveCharacterCorrelation (q : ℕ) (a b : ℤ) : ℂ :=
  ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), χ a * star (χ b)

/-- Summing primitive correlations over conductors dividing the level recovers
the full character orthogonality relation at units. -/
theorem sum_divisors_primitiveCharacterCorrelation {q : ℕ} [NeZero q] {a b : ℤ}
    (ha : IsCoprime a (q : ℤ)) (hb : IsCoprime b (q : ℤ)) :
    ∑ d ∈ q.divisors, primitiveCharacterCorrelation d a b =
      if a ≡ b [ZMOD (q : ℤ)] then (q.totient : ℂ) else 0 := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ a * star (χ b) := by
      rw [sum_by_primitive_conductor, ← Finset.sum_attach q.divisors (fun d => primitiveCharacterCorrelation d a b)]
      refine sum_congr rfl fun d _ => ?_
      simp only [primitiveCharacterCorrelation, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hb]
    _ = _ := by
      rw [sum_chars_mul_conj_eq _ ((ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hb.symm)]
      simp only [ZMod.intCast_eq_intCast_iff]

/-- The congruence in primitive orthogonality restricts the divisors to the gcd
of the modulus with the absolute difference of the two integers. -/
theorem divisors_filter_int_modEq (q : ℕ) [NeZero q] (a b : ℤ) :
    q.divisors.filter (fun d : ℕ => a ≡ b [ZMOD (d : ℤ)]) = (q.gcd (b-a).natAbs).divisors := by
  ext d
  have hg := Nat.gcd_pos_of_pos_left (b-a).natAbs (NeZero.pos q)
  simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.modEq_iff_dvd, Int.natCast_dvd]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg.ne'⟩, fun h => ⟨⟨h.1.1, NeZero.ne q⟩, h.1.2⟩⟩

/-- Primitive orthogonality at units: the correlation is a finite Möbius-weighted
sum of φ(d) over divisors of gcd(q, |b-a|). -/
theorem primitiveCharacterCorrelation_eq_sum {q : ℕ} [NeZero q] {a b : ℤ}
    (ha : IsCoprime a (q : ℤ)) (hb : IsCoprime b (q : ℤ)) :
    primitiveCharacterCorrelation q a b =
      ∑ d ∈ (q.gcd (b-a).natAbs).divisors, (μ (q / d) : ℂ) * d.totient := by
  let S : Set ℕ := {n | IsCoprime a (n : ℤ) ∧ IsCoprime b (n : ℤ)}
  have hS (m n : ℕ) (hd : m ∣ n) (hn : n ∈ S) : m ∈ S :=
    ⟨hn.1.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hd),
      hn.2.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hd)⟩
  let g (n : ℕ) : ℂ := if a ≡ b [ZMOD (n : ℤ)] then n.totient else 0
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun n => primitiveCharacterCorrelation n a b) (g := g) S hS).mp (by
      intro n hn hcop
      let : NeZero n := ⟨hn.ne'⟩
      exact sum_divisors_primitiveCharacterCorrelation hcop.1 hcop.2)
  have hi := (h q (NeZero.pos q) ⟨ha, hb⟩).symm
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (μ x : ℂ) * g y)] at hi
  rw [← divisors_filter_int_modEq, sum_filter]
  simpa only [g, mul_ite, mul_zero] using hi

/-- If either argument is a nonunit, the primitive correlation vanishes term by term. -/
theorem primitiveCharacterCorrelation_eq_zero_of_nonunit {q : ℕ} (a b : ℤ)
    (h : ¬ (IsCoprime a (q : ℤ) ∧ IsCoprime b (q : ℤ))) : primitiveCharacterCorrelation q a b = 0 := by
  apply sum_eq_zero
  intro χ _
  by_cases ha : IsCoprime a (q : ℤ)
  · rw [(χ.apply_eq_zero_iff b).mpr (fun hb => h ⟨ha, hb⟩), star_zero, mul_zero]
  · rw [(χ.apply_eq_zero_iff a).mpr ha, zero_mul]

/-- The absolute value of the primitive correlation is at most gcd(q, |b−a|),
without any unit hypothesis. -/
theorem norm_primitiveCharacterCorrelation_le (q : ℕ) [NeZero q] (a b : ℤ) :
    ‖primitiveCharacterCorrelation q a b‖ ≤ (q.gcd (b-a).natAbs : ℝ) := by
  by_cases H : IsCoprime a (q : ℤ) ∧ IsCoprime b (q : ℤ)
  · rw [primitiveCharacterCorrelation_eq_sum H.1 H.2]
    calc
      _ ≤ ∑ d ∈ (q.gcd (b-a).natAbs).divisors, ‖(μ (q / d) : ℂ) * d.totient‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ (q.gcd (b-a).natAbs).divisors, (d.totient : ℝ) := by
        refine sum_le_sum fun d _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        have hm : ‖(μ (q / d) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast (@ArithmeticFunction.abs_moebius_le_one (q/d))
        exact mul_le_of_le_one_left (by positivity) hm
      _ = _ := by exact_mod_cast Nat.sum_totient (q.gcd (b-a).natAbs)
  · rw [primitiveCharacterCorrelation_eq_zero_of_nonunit a b H, norm_zero]
    positivity

/-- If the two unit arguments differ by a number coprime to the modulus,
the primitive correlation reduces to μ(q). -/
theorem primitiveCharacterCorrelation_of_coprime_sub {q : ℕ} [NeZero q] {a b : ℤ}
    (ha : IsCoprime a (q : ℤ)) (hb : IsCoprime b (q : ℤ)) (hc : q.Coprime (b-a).natAbs) :
    primitiveCharacterCorrelation q a b = (μ q : ℂ) := by
  rw [primitiveCharacterCorrelation_eq_sum ha hb, hc.gcd_eq_one]
  simp

/-- Restriction to either parity is the half-sum or half-difference of the
unrestricted primitive correlations at a and −a. -/
theorem primitiveCharacterCorrelation_parity (q : ℕ) (a b : ℤ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive ∧ χ (-1) = s), χ a * star (χ b)) =
      (primitiveCharacterCorrelation q a b + s * primitiveCharacterCorrelation q (-a) b) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simp only [primitiveCharacterCorrelation, sum_filter, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro χ _
  have hneg : χ (-(a : ZMod q)) = χ (-1) * χ a := by
    rw [← neg_one_mul (a : ZMod q), map_mul]
  have hv : χ (-1) = 1 ∨ χ (-1) = -1 := χ.even_or_odd
  rcases hs with rfl | rfl <;> rcases hv with hv | hv <;> by_cases hp : χ.IsPrimitive <;>
    simp [hp, hneg, hv, mul_two] <;> norm_num

end AnalyticNumberTheory.DirichletLFunctions

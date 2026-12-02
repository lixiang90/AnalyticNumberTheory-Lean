import AnalyticNumberTheory.DirichletLFunctions.GaussSums
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Reduction of a Gauss sum at an arbitrary frequency

A frequency of additive conductor d is constant along the fibers of the
reduction to units modulo d. A character nontrivial on the relative kernel
therefore has sum zero. Otherwise each reduced unit contributes with the
same multiplicity, giving the full norm at every frequency.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q d : ℕ} [NeZero q] [NeZero d]

/-- A function on the units modulo d pulled back to the units modulo a multiple q
has its sum multiplied by φ(q)/φ(d). -/
theorem sum_units_comp_reduction (hd : d ∣ q) (W : (ZMod d)ˣ → ℂ) :
    (∑ u : (ZMod q)ˣ, W (ZMod.unitsMap hd u)) =
      (q.totient:ℂ)/d.totient * ∑ v, W v := by
  let π := ZMod.unitsMap hd
  have hright (v : (ZMod d)ˣ) : (∑ u, W (π u * v)) = ∑ u, W (π u) := by
    obtain ⟨s,rfl⟩ := ZMod.unitsMap_surjective hd v
    change (∑ u, W (π u * π s)) = _
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight s) (fun u => W (π u))
  have hleft (u : (ZMod q)ˣ) : (∑ v, W (π u*v)) = ∑ v, W v := Equiv.sum_comp (Equiv.mulLeft (π u)) W
  have havg : (d.totient:ℂ)*(∑ u, W (π u)) = (q.totient:ℂ)*(∑ v, W v) := by
    calc
      _ = ∑ v : (ZMod d)ˣ, ∑ u, W (π u*v) := by simp only [hright, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ = ∑ u : (ZMod q)ˣ, ∑ v, W (π u*v) := sum_comm
      _ = _ := by simp only [hleft, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have ht : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  change (∑ u, W (π u)) = _
  calc
    _ = ((d.totient:ℂ)*(∑ u, W (π u)))/d.totient := by field_simp
    _ = _ := by rw [havg]; ring

/-- A weighted character sum along reduction vanishes if the character does not
descend. If it descends, the reduced character is weighted by φ(q)/φ(d). -/
theorem sum_character_units_comp_reduction (χ : DirichletCharacter ℂ q) (hd : d ∣ q)
    (W : (ZMod d)ˣ → ℂ) :
    (∑ u : (ZMod q)ˣ, χ u * W (ZMod.unitsMap hd u)) =
      if H : χ.FactorsThrough d then
        (q.totient:ℂ)/d.totient * ∑ v : (ZMod d)ˣ, H.χ₀ v * W v
      else 0 := by
  split_ifs with H
  · have hh (u : (ZMod q)ˣ) : χ u = H.χ₀ (ZMod.unitsMap hd u) := by
      conv_lhs => rw [H.eq_changeLevel]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
    simp_rw [hh]
    exact sum_units_comp_reduction hd (fun v => H.χ₀ v * W v)
  · obtain ⟨s,hs,hχ⟩ : ∃ s : (ZMod q)ˣ, ZMod.unitsMap hd s = 1 ∧ χ s ≠ 1 := by
      by_contra! hall
      apply H
      apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
      intro u hu
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      simpa only [MulChar.coe_toUnitHom, Units.val_one] using hall u (MonoidHom.mem_ker.mp hu)
    let F (u : (ZMod q)ˣ) := χ u * W (ZMod.unitsMap hd u)
    have hinv : (∑ u, F (s*u)) = ∑ u, F u := Equiv.sum_comp (Equiv.mulLeft s) F
    have hterm (u : (ZMod q)ˣ) : F (s*u) = χ s * F u := by
      simp only [F, Units.val_mul, map_mul, hs, one_mul, mul_assoc]
    simp_rw [hterm] at hinv
    rw [← mul_sum] at hinv
    exact eq_zero_of_mul_eq_self_left hχ hinv

/-- A Gauss sum may be summed just over the units: its terms on nonunits vanish. -/
theorem gaussSum_eq_sum_units (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    gaussSum χ a = ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar (a*(u:ZMod q)) := by
  change (∑ t : ZMod q, χ t * ZMod.stdAddChar (a*t)) = _
  symm
  apply Fintype.sum_of_injective (fun u : (ZMod q)ˣ => (u:ZMod q)) Units.val_injective
  · intro t ht
    have hn : ¬IsUnit t := fun h => ht ⟨h.unit,h.unit_spec⟩
    rw [MulChar.map_nonunit χ hn, zero_mul]
  · intro u
    rfl

/-- Scaling the frequency from a/d to (q/d)a/q either descends the character
or annihilates its Gauss sum. The frequency a is any integer. -/
theorem gaussSum_scaled_frequency (χ : DirichletCharacter ℂ q) (hd : d ∣ q) (a : ℤ) :
    gaussSum χ ((((q/d:ℕ):ℤ)*a : ℤ):ZMod q) =
      if H : χ.FactorsThrough d then (q.totient:ℂ)/d.totient * gaussSum H.χ₀ (a:ZMod d)
      else 0 := by
  have hd₀ : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm₀ : ((q/d:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) (NeZero.pos d)).ne'
  have hp : ((q/d:ℕ):ℂ)*(d:ℂ) = (q:ℂ) := by exact_mod_cast Nat.div_mul_cancel hd
  have hphase (u : (ZMod q)ˣ) :
      ZMod.stdAddChar (((((q/d:ℕ):ℤ)*a : ℤ):ZMod q)*(u:ZMod q)) =
      ZMod.stdAddChar ((a:ZMod d)*(ZMod.unitsMap hd u:ZMod d)) := by
    have h₁ : (((((q/d:ℕ):ℤ)*a)*((u:ZMod q).val:ℤ):ℤ):ZMod q) =
        ((((q/d:ℕ):ℤ)*a : ℤ):ZMod q)*(u:ZMod q) := by simp
    have h₂ : ((a*((u:ZMod q).val:ℤ):ℤ):ZMod d) = (a:ZMod d)*(ZMod.unitsMap hd u:ZMod d) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_val, ZMod.unitsMap_val]
    rw [← h₁, ← h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [← hp]
    field_simp
  rw [gaussSum_eq_sum_units]
  simp_rw [hphase]
  rw [sum_character_units_comp_reduction χ hd (fun v => ZMod.stdAddChar ((a:ZMod d)*(v:ZMod d)))]
  split_ifs with H
  · rw [gaussSum_eq_sum_units]
  · rfl

/-- At a reduced frequency the complex phase and magnitude are determined by
the induced character, the Möbius function and one primitive Gauss sum. -/
theorem gaussSum_scaled_frequency_of_coprime (χ : DirichletCharacter ℂ q)
    (hd : d ∣ q) {b : ℕ} (hb : b.Coprime d) :
    gaussSum χ (((q / d) * b : ℕ) : ZMod q) =
      if H : χ.FactorsThrough d then
        let ψ := H.χ₀
        letI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
        (q.totient : ℂ) / d.totient * (star (ψ b) *
          ((ArithmeticFunction.moebius (d / ψ.conductor) : ℂ) *
            ψ.primitiveCharacter (d / ψ.conductor : ℕ) * gaussSum ψ.primitiveCharacter 1))
      else 0 := by
  have h := gaussSum_scaled_frequency χ hd (b : ℤ)
  simp only [← Nat.cast_mul, Int.cast_natCast] at h
  rw [h]
  split_ifs with H
  · rw [gaussSum_eq_star_mul_of_coprime _ hb, gaussSum_one_eq_moebius_mul_primitive]
  · rfl

/-- Put d=q/gcd(a,q) and f=cond(χ). The norm at frequency a is
(φ(q)/φ(d))√f when f divides d and d/f is squarefree and coprime to f,
and is zero otherwise. This includes frequency zero. -/
theorem norm_gaussSum_frequency (χ : DirichletCharacter ℂ q) (a : ℕ) :
    let d := q / a.gcd q
    ‖gaussSum χ (a:ZMod q)‖ =
      if χ.conductor ∣ d ∧ Squarefree (d/χ.conductor) ∧ (d/χ.conductor).Coprime χ.conductor
      then (q.totient:ℝ)/d.totient * Real.sqrt χ.conductor else 0 := by
  intro D
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a (NeZero.pos q)
  have hgq : g ∣ q := Nat.gcd_dvd_right a q
  have hD : 0 < D := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hgq) hg
  let : NeZero D := ⟨hD.ne'⟩
  have hd : D ∣ q := Nat.div_dvd_of_dvd hgq
  have hquot : q/D = g := Nat.div_eq_of_eq_mul_left hD ((Nat.div_mul_cancel hgq).symm.trans (mul_comm D g))
  have ha : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)
  have hcop : (a/g).Coprime D := Nat.coprime_div_gcd_div_gcd hg
  have hr := gaussSum_scaled_frequency χ hd ((a/g:ℕ):ℤ)
  simp only [hquot, ← Nat.cast_mul, ha, Int.cast_natCast] at hr
  rw [hr]
  by_cases H : χ.FactorsThrough D
  · have hf : H.χ₀.conductor = χ.conductor := by
      conv_rhs => rw [H.eq_changeLevel, DirichletCharacter.conductor_changeLevel]
    have hc := χ.conductor_dvd_of_mem_conductorSet H
    simp only [dite_eq_left H, hc, true_and]
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, gaussSum_eq_star_mul_of_coprime _ hcop,
      norm_mul, norm_star, norm_char_eq_one_of_coprime _ hcop, one_mul, norm_gaussSum_one_eq, hf]
    split_ifs <;> simp
  · have hf : ¬ χ.conductor ∣ D := fun hc => H ((χ.mem_conductorSet_iff_conductor_dvd hd).mpr hc)
    simp [H,hf]

/-- Exact support of the Gauss transform, including the principal character
and frequency zero. -/
theorem gaussSum_frequency_ne_zero_iff (χ : DirichletCharacter ℂ q) (a : ℕ) :
    let d := q / a.gcd q
    gaussSum χ (a : ZMod q) ≠ 0 ↔
      χ.conductor ∣ d ∧ Squarefree (d / χ.conductor) ∧ (d / χ.conductor).Coprime χ.conductor := by
  intro D
  have hg := Nat.gcd_pos_of_pos_right a (NeZero.pos q)
  have hD : 0 < D := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right a q)) hg
  have htq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have htD : 0 < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  have hf : 0 < (χ.conductor : ℝ) := by exact_mod_cast conductor_pos χ
  rw [← norm_pos_iff, norm_gaussSum_frequency]
  split_ifs with h
  · exact iff_of_true (mul_pos (div_pos htq htD) (Real.sqrt_pos.mpr hf)) h
  · exact iff_of_false (lt_irrefl _) h

end AnalyticNumberTheory.DirichletLFunctions

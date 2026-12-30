import AnalyticNumberTheory.SieveMethods.BinarySieveWindows
import AnalyticNumberTheory.SieveMethods.BrunFactorialRemainder

/-! # Comparison of prime windows with the two-residue sieve -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- Exponentiating the sum of the local densities costs at most the
reciprocal Euler product over the same window. -/
theorem exp_sieveWindowMass_le_factor (L : List ℕ) (W : ℕ → Prop) (g : ℕ → ℝ)
    (hg : ∀ p∈L, g p < 1) : Real.exp (sieveWindowMass L W g) ≤ sieveWindowFactor L W g := by
  induction L with
  | nil => simp [sieveWindowMass,sieveWindowFactor]
  | cons p L ih =>
    have htail := ih (fun k hk => hg k (List.mem_cons_of_mem _ hk))
    change Real.exp ((if W p then g p else 0) + sieveWindowMass L W g) ≤
      (if W p then (1-g p)⁻¹ else 1) * sieveWindowFactor L W g
    rw [Real.exp_add]
    by_cases h : W p
    · rw [ite_eq_left h,ite_eq_left h]
      have hp : 0 < 1-g p := sub_pos.mpr (hg p (by simp))
      have hlin : 1-g p ≤ Real.exp (-g p) := by linarith [Real.add_one_le_exp (-g p)]
      have he := inv_anti₀ hp hlin
      rw [Real.exp_neg,inv_inv] at he
      exact mul_le_mul he htail (Real.exp_pos _).le (inv_nonneg.mpr hp.le)
    · simpa [h] using htail

/-- Any set of distinct sifting primes with densities at most the local
two-residue densities has reciprocal window product bounded by P(w/2)/P(z).
The inclusive left endpoint also covers primes equal to w. -/
theorem sieveWindowFactor_le_binarySieveProduct_quotient {L : List ℕ} (hL : L.Nodup)
    {z w : ℝ} (hw : 0 < w) (hwz : w/2 ≤ z) (hp : ∀ p∈L, p∈primeFinset z)
    (g : ℕ → ℝ) (hg : ∀ p∈L, g p ≤ twinOmega p/(p:ℝ)) :
    sieveWindowFactor L (fun p => w ≤ (p:ℝ)) g ≤ binarySieveProduct (w/2)/binarySieveProduct z := by
  let V (p : ℕ) : ℝ := 1-twinOmega p/(p:ℝ)
  let F := L.toFinset.filter (fun p : ℕ => w ≤ (p:ℝ))
  let Z := primeFinset z
  let U := primeFinset (w/2)
  have hV {p : ℕ} (hpp : p.Prime) : 0 < V p :=
    sub_pos.mpr ((twinSieveData 0).density_lt_one_of_prime hpp)
  have hV₁ {p : ℕ} (hpp : p.Prime) : V p ≤ 1 :=
    sub_le_self _ ((twinSieveData 0).density_nonneg_of_prime hpp)
  have hsub : U ⊆ Z := by
    intro p h; obtain ⟨hp',hb⟩ := mem_primeFinset_iff.mp h
    exact mem_primeFinset_iff.mpr ⟨hp',hb.trans hwz⟩
  have hF : F ⊆ Z \ U := by
    intro p h
    obtain ⟨hpl,hwp⟩ := Finset.mem_filter.mp h
    refine mem_sdiff.mpr ⟨hp p (List.mem_toFinset.mp hpl),?_⟩
    intro hmem
    linarith [(mem_primeFinset_iff.mp hmem).2]
  have hprod : binarySieveProduct z = (∏ p∈Z \ U,V p)*binarySieveProduct (w/2) :=
    (Finset.prod_sdiff hsub).symm
  have hpos : 0 < ∏ p∈Z \ U,V p :=
    Finset.prod_pos fun _ hp' => hV (mem_primeFinset_iff.mp (mem_sdiff.mp hp').1).1
  calc
    _ = ∏ p∈F,(1-g p)⁻¹ := by
      rw [sieveWindowFactor,←List.prod_toFinset _ hL,←Finset.prod_filter]
    _ ≤ ∏ p∈F,(V p)⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro p hm
        have hpl := List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
        have hpp := (mem_primeFinset_iff.mp (hp p hpl)).1
        exact inv_nonneg.mpr ((hV hpp).le.trans (sub_le_sub_left (hg p hpl) _))
      · intro p hm
        have hpl := List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
        exact inv_anti₀ (hV (mem_primeFinset_iff.mp (hp p hpl)).1) (sub_le_sub_left (hg p hpl) _)
    _ ≤ ∏ p∈Z \ U,(V p)⁻¹ := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hF
      · intro p hm; exact inv_nonneg.mpr (hV (mem_primeFinset_iff.mp (mem_sdiff.mp (hF hm)).1).1).le
      · intro p hm _
        have hpp := (mem_primeFinset_iff.mp (mem_sdiff.mp hm).1).1
        simpa using inv_anti₀ (hV hpp) (hV₁ hpp)
    _ = _ := by
      rw [Finset.prod_inv_distrib,eq_div_iff (binarySieveProduct_pos z).ne',hprod,←mul_assoc,
        inv_mul_cancel₀ hpos.ne',one_mul]

/-- For all sufficiently large z, every subset of the primes up to z
simultaneously obeys the exponential mass and product bounds in every
Brun layer if its local densities are bounded by the two-residue model. -/
theorem eventually_two_residue_layer_bounds {q u : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hqu : Real.exp (-u) < q) :
    ∀ᶠ z : ℝ in atTop, ∀ (L : List ℕ), L.Nodup → (∀ p∈L, p∈primeFinset z) →
      ∀ g : ℕ → ℝ, (∀ p∈L, g p ≤ twinOmega p/(p:ℝ)) → ∀ i : ℕ,
      sieveWindowFactor L (fun p => brunGeometricCutoff z q i ≤ (p:ℝ)) g ≤ Real.exp (2*u*((i+1:ℕ):ℝ)) ∧
      sieveWindowMass L (fun p => brunGeometricCutoff z q i ≤ (p:ℝ)) g ≤ 2*u*((i+1:ℕ):ℝ) := by
  filter_upwards [eventually_binarySieveProduct_windows hq hqu,eventually_gt_atTop (1:ℝ)] with z hw hz
  intro L hL hp g hg i
  have hw₀ : 0 < brunGeometricCutoff z q i := Real.exp_pos _
  have hwz : brunGeometricCutoff z q i ≤ z := by
    calc
      _ ≤ Real.exp (Real.log z) := Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (Real.log_nonneg hz.le) (pow_le_one₀ hq.le hq₁))
      _ = z := Real.exp_log (by linarith)
  have hD := (sieveWindowFactor_le_binarySieveProduct_quotient hL hw₀ (by linarith) hp g hg).trans (hw i)
  refine ⟨hD,Real.exp_le_exp.mp ((exp_sieveWindowMass_le_factor _ _ _ ?_).trans hD)⟩
  intro p hpl
  exact (hg p hpl).trans_lt ((twinSieveData 0).density_lt_one_of_prime (mem_primeFinset_iff.mp (hp p hpl)).1)

end AnalyticNumberTheory.SieveMethods

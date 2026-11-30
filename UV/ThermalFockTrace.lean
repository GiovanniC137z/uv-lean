import UV.ContinueOrderedTorusShell
import UV.ContinueWilsonGraphHopSum
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Free Gibbs sums over occupation configurations on a fixed sector plane. -/
noncomputable section
namespace UV.ThermalPair
open Real MeasureTheory Set

/-- Weight of a joint finite-support occupation configuration. -/
def occupationWeight {ι : Type*} (q : ι → ℝ) (a : ι →₀ ℕ) :=
  a.prod (fun i n => q i ^ n)

set_option maxHeartbeats 700000 in
/-- Full bosonic counting bound. Each finite collection of configurations
embeds into the configurations on the union of its occupied modes, where
the thermal sum factors into independent geometric series. -/
theorem occupation_sum {ι : Type*} (q : ι → ℝ) {Q : ℝ} (hQ : Q<1)
    (hq : ∀ i, 0≤q i ∧ q i≤Q) (hs : Summable q) :
    Summable (occupationWeight q) ∧
      (∑' a, occupationWeight q a) ≤ exp ((∑' i, q i)/(1-Q)) := by
  classical
  have pos (a : ι →₀ ℕ) : 0≤occupationWeight q a :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (hq i).1 _)
  have finiteBound (S : Finset (ι →₀ ℕ)) :
      ∑ a ∈ S, occupationWeight q a ≤ exp ((∑' i, q i)/(1-Q)) := by
    let T := S.biUnion Finsupp.support
    have cover (a) (ha : a∈S) : a.support ⊆ T := Finset.subset_biUnion_of_mem _ ha
    let restrict (a : ι →₀ ℕ) (i : T) := a i
    let wt (v : T → ℕ) := ∏ i : T, q i ^ v i
    have inj : Set.InjOn restrict (S : Set (ι →₀ ℕ)) := by
      intro a ha b hb he
      ext i
      by_cases hi : i ∈ T
      · exact congrFun he ⟨i,hi⟩
      · have aa : i ∉ a.support := fun hy => hi (cover a ha hy)
        have bb : i ∉ b.support := fun hy => hi (cover b hb hy)
        rw [Finsupp.notMem_support_iff.mp aa,Finsupp.notMem_support_iff.mp bb]
    have eq (a) (ha : a∈S) : occupationWeight q a = wt (restrict a) := by
      rw [occupationWeight,Finsupp.prod_of_support_subset a (cover a ha) _ (by simp)]
      exact (Finset.prod_coe_sort T (fun i => q i^a i)).symm
    have single (i : T) := hasSum_geometric_of_lt_one (hq i).1 ((hq i).2.trans_lt hQ)
    have I (i : T) : Integrable (fun n : ℕ => q i^n) Measure.count := by
      apply integrable_count_iff.mpr
      simpa only [Real.norm_of_nonneg (pow_nonneg (hq i).1 _)] using (single i).summable
    have piCount : Measure.pi (fun _ : T => (Measure.count : Measure ℕ)) = Measure.count := by
      apply Measure.ext_of_singleton; intro n
      rw [← Set.univ_pi_singleton n,Measure.pi_pi,Set.univ_pi_singleton]; simp
    have Ip := Integrable.fintype_prod I
    rw [piCount] at Ip
    have wtpos v : 0≤wt v := Finset.prod_nonneg (fun i _ => pow_nonneg (hq i).1 _)
    have hsw : Summable wt := by
      simpa only [wt,Real.norm_of_nonneg (wtpos _)] using integrable_count_iff.mp Ip
    have factor : (∑' v, wt v) = ∏ i : T, (1-q i)⁻¹ := by
      calc
        _ = ∫ v, wt v ∂Measure.count := by simpa [Measure.real] using (integral_countable' Ip).symm
        _ = _ := by
          rw [←piCount]
          dsimp only [wt]
          rw [integral_fintype_prod_eq_prod]
          apply Finset.prod_congr rfl
          intro i _
          rw [integral_countable' (I i)]
          simpa [Measure.real] using (single i).tsum_eq
    have oneBound (i : T) : (1-q i)⁻¹ ≤ exp (q i/(1-Q)) := by
      have hp := sub_pos.mpr ((hq i).2.trans_lt hQ)
      calc
        _ = q i/(1-q i)+1 := by field_simp; ring
        _ ≤ q i/(1-Q)+1 := by
          apply add_le_add_right
          exact div_le_div_of_nonneg_left (hq i).1 (sub_pos.mpr hQ) (by linarith [(hq i).2])
        _ ≤ _ := add_one_le_exp _
    calc
      _ = ∑ v ∈ S.image restrict, wt v := by rw [Finset.sum_image inj]; exact Finset.sum_congr rfl eq
      _ ≤ ∑' v, wt v := hsw.sum_le_tsum _ (fun v _ => wtpos v)
      _ = _ := factor
      _ ≤ ∏ i : T, exp (q i/(1-Q)) := Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr ((hq i).2.trans hQ.le))) (fun i _ => oneBound i)
      _ ≤ exp ((∑' i, q i)/(1-Q)) := by
        rw [← exp_sum,← Finset.sum_div, Finset.sum_coe_sort]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => (hq i).1)) (sub_pos.mpr hQ).le)
  exact ⟨summable_of_sum_le pos finiteBound,(summable_of_sum_le pos finiteBound).tsum_le_of_sum_le finiteBound⟩

open UV.SectorPlane

private theorem one_particle_heat {t d : ℝ} (ht : 0<t) (hd : 0<d) :
    Summable (fun k : OrderedHopWinding => exp (-t*‖orderedTorusMomentum (fun _ => d) k‖)) := by
  let c := t*d/3
  have hc : 0<c := by dsimp [c]; positivity
  let f := fun (n : ℤ) => exp (-c*|(n:ℝ)|)
  have hNat : Summable (fun n : ℕ => exp (-c*(n:ℝ))) := by
    simpa [neg_mul,mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have hInt : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have habs (n : ℕ) : |(n:ℝ)|=(n:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    constructor <;> simpa [f,habs] using hNat
  have H := UV.wilson_summable_product (V := Fin 3) (fun _ (n : ℤ) => (exp_pos (-c*|(n:ℝ)|)).le)
    (fun _ => hInt)
  apply H.of_nonneg_of_le (fun _ => (exp_pos _).le)
  intro k
  let P := orderedTorusMomentum (fun _ => d) k
  have bound (i : Fin 3) : d*|(k i:ℝ)| ≤ ‖P‖ := by
    have h := PiLp.norm_apply_le P i
    change |d*(k i:ℝ)| ≤ _ at h
    simpa [abs_mul,abs_of_pos hd] using h
  change _ ≤ ∏ i, exp (-c*|(k i:ℝ)|)
  rw [←exp_sum,exp_le_exp,Fin.sum_univ_three]
  dsimp [c]
  nlinarith only [mul_le_mul_of_nonneg_left (bound 0) ht.le,
    mul_le_mul_of_nonneg_left (bound 1) ht.le,mul_le_mul_of_nonneg_left (bound 2) ht.le]

abbrev PairFermionMode := Fin 4 × OrderedHopWinding
abbrev MaxwellMode := Fin 2 × {k : OrderedHopWinding // k≠0}
abbrev ComparisonMode := PairFermionMode ⊕ MaxwellMode

/-- Two massive spin-half species and the two transverse photon polarizations,
with the harmonic photon excluded and photon energy halved in the comparison. -/
def referenceEnergy (d m : ℝ) : ComparisonMode → ℝ
  | .inl (_,k) => sqrt (m^2+‖orderedTorusMomentum (fun _ => d) k‖^2)
  | .inr (_,k) => ‖orderedTorusMomentum (fun _ => d) k.val‖/2

abbrev FreeOccupation := {a : ComparisonMode →₀ ℕ // ∀ i : PairFermionMode, a (.inl i) ≤ 1}

instance : Nonempty FreeOccupation := ⟨⟨0,by simp⟩⟩

def freeEnergy (d m : ℝ) (a : FreeOccupation) :=
  a.val.sum (fun i n => (n : ℝ)*referenceEnergy d m i)

/-- Finite free many-body comparison trace. The fermionic exclusion is imposed
on all four spin/species slots. Every nonzero photon mode has arbitrary occupation. -/
theorem free_reference_gibbs {d m β : ℝ} (hd : 0<d) (hm : 0<m) (hβ : 0<β) :
    Summable (fun a : FreeOccupation => exp (-β*freeEnergy d m a)) := by
  let q := fun j => exp (-β*referenceEnergy d m j)
  let gap := min m (d/2)
  have gap_pos : 0<gap := lt_min hm (half_pos hd)
  have hf (k : OrderedHopWinding) :
      max m ‖orderedTorusMomentum (fun _ => d) k‖ ≤ sqrt (m^2+‖orderedTorusMomentum (fun _ => d) k‖^2) := by
    apply max_le
    · exact (sqrt_sq hm.le).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · exact (sqrt_sq (norm_nonneg _)).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have lower (i : ComparisonMode) : gap≤referenceEnergy d m i := by
    cases i with
    | inl j => exact (min_le_left ..).trans ((le_max_left ..).trans (hf j.2))
    | inr j =>
      exact (min_le_right ..).trans (div_le_div_of_nonneg_right
        (ordered_torus_gap hd (fun _ => le_rfl) j.2.property) (by norm_num))
  have fermions : Summable (fun k : OrderedHopWinding => exp (-β*sqrt (m^2+‖orderedTorusMomentum (fun _ => d) k‖^2))) := by
    apply (one_particle_heat hβ hd).of_nonneg_of_le (fun _ => (exp_pos _).le)
    intro k
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((le_max_right ..).trans (hf k)) (by linarith))
  have photons := (one_particle_heat (half_pos hβ) hd).comp_injective
    (Subtype.val_injective (p := fun k : OrderedHopWinding => k≠0))
  have single : Summable q := by
    apply Summable.sum
    · apply (summable_prod_of_nonneg (fun _ => (exp_pos _).le)).mpr
      exact ⟨fun _ => fermions,(hasSum_fintype _).summable⟩
    · apply (summable_prod_of_nonneg (fun _ => (exp_pos _).le)).mpr
      refine ⟨fun _ => ?_,(hasSum_fintype _).summable⟩
      apply photons.congr
      intro k
      dsimp [q,referenceEnergy,Function.comp]
      congr 1; ring
  have upper := occupation_sum q (Q := exp (-β*gap)) (exp_lt_one_iff.mpr (by nlinarith))
    (fun i => ⟨(exp_pos _).le,exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lower i) (by linarith))⟩) single
  apply (upper.1.comp_injective (Subtype.val_injective (p := fun a : ComparisonMode →₀ ℕ =>
    ∀ i : PairFermionMode, a (.inl i)≤1))).congr
  intro a
  dsimp [occupationWeight,freeEnergy,Finsupp.prod,Finsupp.sum,Function.comp,q]
  rw [Finset.mul_sum, exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← exp_nat_mul]
  congr 1; ring

end UV.ThermalPair

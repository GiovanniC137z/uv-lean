import UV.HeatLinkMixedMark

/-! Mixed external differences of every physical contact and free
propagator in the subset-indexed inverse. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Soft
local instance instMeasurableSpaceHeatLinkMixedSource : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkMixedSource : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r n d : ℕ} {σ m v C : ℝ}

theorem Mixed.forget {F : Field r} (h : Mixed true n C F) : Mixed false n C F := by
  induction n generalizing F C with
  | zero => exact fun q => ⟨(h q).meas,(h q).bd,by simp⟩
  | succ n ih => exact ⟨fun q => ⟨(h.1 q).meas,(h.1 q).bd,by simp⟩, fun i x => ih (h.2 i x)⟩

private theorem split_R (hv : 0<v) (σ : ℝ) (a b : K) :
    propagator v σ a - propagator v σ b =
      -(propagator v σ a * (kinetic σ a - kinetic σ b) * propagator v σ b) := by
  let D := fun k => (v:ℂ) • (1:M) + kinetic σ k
  have he : kinetic σ a - kinetic σ b = D a-D b := by simp [D]
  rw [he,propagator,propagator,Matrix.nonsing_inv_eq_ringInverse,Matrix.nonsing_inv_eq_ringInverse]
  change Ring.inverse (D a) - Ring.inverse (D b) = _
  rw [mul_sub,sub_mul,Ring.inverse_mul_cancel _ (free_symbol_isUnit hv σ a),
    mul_assoc (Ring.inverse (D a)) (D b),Ring.mul_inverse_cancel _ (free_symbol_isUnit hv σ b),one_mul,mul_one,neg_sub]

theorem mixed_R (r n : ℕ) (hm : 0<m) (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : ℝ),m≤v → ∀ (s : Q r → K),Shift s →
      Mixed false n (C*v⁻¹) (fun q k => propagator v σ (k+s q)) := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,fun v hv s _ q => ?_⟩
    rw [one_mul]
    exact ⟨(flat_propagator_measurable (hm.trans_le hv) σ).comp (measurable_id.add_const _),
      fun k => propagator_norm (hm.trans_le hv) σ _, by simp⟩
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih
    obtain ⟨D,hD,L⟩ := mark_bound r n 0 hσ
    let E := 2^n*(2^n*C*D)*C
    have hE : 0≤E := by unfold E; positivity
    refine ⟨C+C+E*m⁻¹,by positivity,fun v hv s hs => ?_⟩
    let A : Field r := fun q k => propagator v σ (k+s q)
    have hA : Mixed false n (C*v⁻¹) A := H v hv s hs
    have hvp := hm.trans_le hv
    have hemi : 0≤E*m⁻¹ := by positivity
    refine ⟨fun q => (hA.cap q).mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),fun i x => ?_⟩
    change Mixed false n _ (step i x A)
    by_cases hx : ‖x‖≤1
    · let B : Field r := fun q k => kinetic σ (k+s q)
      have hB : Mixed true n (D*‖x‖) (step i x B) := by
        simpa only [mark,iteratedFDeriv_zero_apply,B] using step_mark hD L (Fin.elim0) s hs i x
      have he : step i x A = -((fun q => A (q+Pi.single i x)) * step i x B * A) := by
        funext q k
        exact split_R hvp σ _ _
      rw [he,w,min_eq_right hx]
      refine (((hA.shift (Pi.single i x)).mul hB.forget).mul hA).neg.mono ?_
      calc
        _ = E*v⁻¹*(v⁻¹*‖x‖) := by dsimp [E]; ring
        _ ≤ E*m⁻¹*(v⁻¹*‖x‖) := by gcongr
        _ ≤ _ := by rw [mul_assoc (C+C+E*m⁻¹)]; gcongr; linarith
    · rw [w,min_eq_left (le_of_not_ge hx),mul_one]
      refine ((hA.shift (Pi.single i x)).add hA.neg).mono ?_
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hemi) (by positivity)

theorem transfer_shift (T : Finset (Fin r)) : Shift (fun q => ∑ j∈T,q j) := by
  intro i x
  refine ⟨if i∈T then x else 0,by split <;> simp,fun q => ?_⟩
  simp [Pi.single_apply,Finset.sum_add_distrib]

def route (T : Finset (Fin r)) (e : Fin d → Fin r) (t : Fin d → ℝ) (q : Q r) :=
  (∑ j∈T,q j) + ∑ j,t j • (-q (e j))

theorem route_shift (T : Finset (Fin r)) (e : Fin d → Fin r) (he : Function.Injective e)
    (ht : ∀ j,e j∈T) (t : Fin d → ℝ) (h : ∀ j,t j∈Icc (0:ℝ) 1) : Shift (route T e t) := by
  intro i x
  have eq (q : Q r) : route T e t (q+Pi.single i x) = route T e t q +
      ((if i∈T then x else 0)+∑ j,t j • (-(Pi.single i x : Q r) (e j))) := by
    unfold route
    simp only [Pi.add_apply,neg_add,smul_add,Finset.sum_add_distrib]
    rw [show (∑ j∈T,(Pi.single i x : Q r) j) = if i∈T then x else 0 by simp [Pi.single_apply]]
    abel
  refine ⟨_,?_,eq⟩
  by_cases hi : ∃ j,e j=i
  · obtain ⟨j,rfl⟩ := hi
    rw [if_pos (ht j),Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Pi.single_eq_same,
      smul_neg,←sub_eq_add_neg,show x-t j • x=(1-t j) • x by rw [sub_smul,one_smul]]
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (h j).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (h j).1)
    intro k _ hn
    simp [Pi.single_eq_of_ne (he.ne hn)]
  · push Not at hi
    simp [Pi.single_eq_of_ne (hi _)]
    split <;> simp

theorem mixed_contact (n : ℕ) (hσ : 0<σ) (T S : Finset (Fin r)) (hs : S⊂T) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : ℝ) (u : Fin r → UnitVector K),
      Mixed true n C (fun q k => massEntry v σ u q T S k) := by
  let J := T\S
  have hJ : J.Nonempty := Finset.sdiff_nonempty.mpr hs.2
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hJ).ne'
  let e := (Fintype.equivFinOfCardEq (show Fintype.card J = d+1 by simpa using hd)).symm
  let b := fun i => (e i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.injective
  have ht (i) : b i∈T := (Finset.mem_sdiff.mp (e i).property).1
  obtain ⟨C,hC,H⟩ := mark_bound r n d hσ
  refine ⟨C,hC,fun v u => ?_⟩
  let F := fun (t : Fin (d+1) → ℝ) (q : Q r) (k : K) => mark σ (u ∘ b) (k+route T b t q)
  have he (q : Q r) (k : K) :
      massEntry v σ u q T S k = ∫ t,F t q k ∂twoBandPathFractions (d+1) := by
    have prod (z) : (∏ i,chordLeg (u (b i)) (q (b i)) 0 z) = ∏ i∈J,chordLeg (u i) (q i) 0 z :=
      (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans
        (Finset.prod_finset_coe (fun i => chordLeg (u i) (q i) 0 z) J)
    have sum : (∑ i,q (b i)) = ∑ i∈J,q i :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (Finset.sum_finset_coe q J)
    have add : (∑ i∈S,q i) + ∑ i∈J,q i = ∑ i∈T,q i := by
      rw [add_comm,Finset.sum_sdiff hs.1]
    have hh := straight_chord_fourier hσ (u ∘ b) (q ∘ b) (k+∑ i∈S,q i) 0
    have hne := (Finset.ssubset_iff_subset_ne.mp hs).2.symm
    simp only [Function.comp_apply,zero_add,prod,sum,add_assoc,add,
      show ∀ x,phase x 0=1 by simp [phase],one_smul,contactAverage,chordShift] at hh
    rw [massEntry,if_neg hne,zero_add]
    simpa only [markedSourceHop,J,F,route,add_assoc] using hh
  rw [show (fun q k => massEntry v σ u q T S k) =
    (fun q k => ∫ t,F t q k ∂twoBandPathFractions (d+1)) from funext fun q => funext (he q)]
  apply mixed_average
  · intro q
    apply (mark_continuous _ _).measurable.comp
    unfold route
    fun_prop
  · have ha : ∀ᵐ t ∂twoBandPathFractions (d+1),∀ j,t j∈Icc (0:ℝ) 1 := by
      apply Filter.eventually_all.mpr
      intro i
      exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
    exact ha.mono fun t h => H _ _ (route_shift T b hb ht t h)

end UV.HeatLinkMarks.Soft

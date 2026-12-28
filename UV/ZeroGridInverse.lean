import UV.ZeroGridMarks

/-! Real resolvent differences and all coincident straight-link derivatives. The carrier translates may be arbitrary and the constants are independent of the labels on the external legs. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridInverseMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridInverseBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


open private split_R from UV.HeatLinkMixedSource
variable {σ m : ℝ} {r : ℕ}

theorem grid_R (j : ℕ) (hm : 0<m) (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ Repeated false j C (propagator m σ) := by
  induction j with
  | zero =>
    refine ⟨m⁻¹,by positivity,?_⟩
    exact (show Box false m⁻¹ (propagator m σ) from
      ⟨⟨flat_propagator_measurable hm σ,propagator_norm hm σ,by simp⟩,by simp⟩)
  | succ j ih =>
    obtain ⟨C,hC,H⟩ := ih
    obtain ⟨D,hD,L⟩ := grid_marks j 0 hσ
    let E := 2^j*(2^j*C*D)*C
    have hE : 0≤E := by unfold E; positivity
    refine ⟨C+E,by positivity,⟨H.box.mono (le_add_of_nonneg_right hE),fun x => ?_⟩⟩
    have h : Repeated true j (D*‖x‖) (diff x (kinetic σ)) := by
      have e : mark σ (Fin.elim0 : Fin 0 → UnitVector K) = kinetic σ := by
        funext k
        simp [mark]
      rw [←e]
      exact grid_mark_step hD L Fin.elim0 x
    have he : diff x (propagator m σ) =
        -((fun k => propagator m σ (k+x)) * diff x (kinetic σ) * propagator m σ) := by
      funext k
      exact split_R hm σ _ _
    rw [he]
    refine (((H.shift x).mul h.forget).mul H).neg.mono ?_
    calc
      _ = E*‖x‖ := by unfold E; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (norm_nonneg _)

theorem grid_contact (n : ℕ) (hσ : 0<σ) (T S : Finset (Fin r)) (hs : S⊂T) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : ℝ) (u : Fin r → UnitVector K),
      ∀ q, Repeated true n C (massEntry v σ u q T S) := by
  let J := T\S
  have hJ : J.Nonempty := Finset.sdiff_nonempty.mpr hs.2
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hJ).ne'
  let e := (Fintype.equivFinOfCardEq (show Fintype.card J = d+1 by simpa using hd)).symm
  let b := fun i => (e i).val
  obtain ⟨C,hC,H⟩ := grid_marks n d hσ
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
  intro q
  rw [show massEntry v σ u q T S = (fun k => ∫ t,F t q k ∂twoBandPathFractions (d+1))
    from funext (he q)]
  refine repeated_average _ (fun t => F t q) ?_ (ae_of_all _ fun t => (H _).shift (route T b t q))
  apply (mark_continuous _ _).measurable.comp
  unfold route
  fun_prop

end UV.ChargedGrid
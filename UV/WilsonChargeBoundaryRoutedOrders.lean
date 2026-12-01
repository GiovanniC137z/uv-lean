import UV.WilsonChargeBoundaryTransfers
import UV.WilsonWienerAveragedTrace

/-! The actual compact Wilson entries at fixed charged labels and fixed
external photon tests, including the transfer of every mixed Wick edge. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.WilsonWiener UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator

theorem dressed_boundary_routed_orders {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V]
    {μ : Measure S} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (t : Fin b→FourierBoundaryPort) :
    let D := fun s z => ∏ v,sampleDressedMark m w (fun j => ((g s).2 j:ℝ))
      (fun j b' x => preparedInterval Z (g s,z) j b' x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    (∫ s,∫ z : PhotonSample×PhotonSample,(testedBoundaryWord t (g s) z:ℂ)*D s z.1 ∂ν.prod ν ∂μ)=
      ∑ c : V→SpinHopChoice,∫ s,
        (resolvedSpinWeight m w i k c (g s)*markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2)
          (fun v => visitHopLength (fun j => ((g s).2 j:ℝ)) (c v)))*
          (positionalBoundaryTransfers owner (fun v => (c v).2.1) (fun v => (c v).2.2)
            (fun v => (i v).2) (fun v => (k v).2) t (g s)) ∂μ := by
  simpa only [positional_boundary_wick_transfers] using
    dressed_boundary_wick_projection hd g mg depth field hZ owner surj hm hw i k t

/-- On the physical closed four-length box the determinant is continuous,
strictly positive, and uniformly bounded above and away from zero. -/
theorem zero_weight_on_length_box {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    Continuous (fun h : Fin 4→HopLength => (wilsonZeroPhotonWeight m w (fun j => (h j:ℝ)):ℂ)) ∧
    ∃ c C : ℝ,0<c ∧ ∀ h : Fin 4→HopLength,c≤wilsonZeroPhotonWeight m w (fun j => (h j:ℝ)) ∧
      ‖(wilsonZeroPhotonWeight m w (fun j => (h j:ℝ)):ℂ)‖≤C := by
  obtain ⟨W,A,rep,pos,read⟩ := physical_weight hm hw
  have cont : Continuous W := by
    have h := rep.continuous.norm
    simpa only [realSpin,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos _)] using h
  have cp : Continuous (fun h : Fin 4→HopLength => lengthPoint (fun j => (h j:ℝ))) := by
    unfold lengthPoint
    fun_prop
  constructor
  · have eq (h : Fin 4→HopLength) := read (fun j => (h j:ℝ)) (fun j => (h j).2)
    simp_rw [←eq]
    exact Complex.continuous_ofReal.comp (cont.comp cp)
  obtain ⟨c,C,hc,bnd⟩ := wilson_free_vacuum_bounds hm hw
  refine ⟨c,C,hc,fun h => ?_⟩
  have H := bnd (fun j => (h j:ℝ)) (fun j => (h j).2)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans_le H.1)] using H


/-- Fixed-label joint boundary observable with the full zero-photon Wilson
determinant under a normalized return and an independently sampled physical
length vector. The same length vector enters the determinant, all charged
spin factors, every marked segment, and each external transfer. -/
theorem zero_weight_dressed_boundary_routed_orders {V : Type} [Fintype V] [DecidableEq V]
    {d : ℝ} (hd : 0<d) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (hZ : Measurable (fun q : IntervalSlot×PhotonSample => Z q.1 q.2))
    {p b : ℕ} (owner : Fin p→V) (surj : Function.Surjective owner) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (i k : V→FourierSpinSlot) (t : Fin b→FourierBoundaryPort) :
    let μ := (normalizedReturn d).prod η
    let W := fun (g : WilsonGeometry) => (wilsonZeroPhotonWeight m w (fun j => (g.2 j:ℝ)):ℂ)
    let D := fun (g : WilsonGeometry) z => ∏ v,sampleDressedMark m w (fun j => (g.2 j:ℝ))
      (fun j b' x => preparedInterval Z (g,z) j b' x) (univ.filter (fun n => owner n=v)).card 0 (i v) (k v)
    (∫ g,W g*∫ z : PhotonSample×PhotonSample,(testedBoundaryWord t g z:ℂ)*D g z.1 ∂ν.prod ν ∂μ)=
      ∑ c : V→SpinHopChoice,∫ g,((W g*resolvedSpinWeight m w i k c g)*
        markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2)
          (fun v => visitHopLength (fun j => (g.2 j:ℝ)) (c v)))*
          positionalBoundaryTransfers owner (fun v => (c v).2.1) (fun v => (c v).2.2)
            (fun v => (i v).2) (fun v => (k v).2) t g ∂μ := by
  intro μ W D
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  obtain ⟨cont,_,C,_,cap⟩ := zero_weight_on_length_box hm hw
  have proj := weighted_dressed_boundary_wick_projection hd id measurable_id
    (measurePreserving_fst (μ:=normalizedReturn d) (ν:=η)) field hZ owner surj hm hw i k t W
    (cont.measurable.comp measurable_snd) (fun g => (cap g.2).2)
  simp only [id_eq,positional_boundary_wick_transfers] at proj
  apply Eq.trans _ proj
  apply integral_congr_ae
  filter_upwards with g
  simp only [D,mul_assoc,integral_const_mul]

end UV.WilsonCharge

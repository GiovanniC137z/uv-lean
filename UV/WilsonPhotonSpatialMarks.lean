import UV.WilsonPhotonPaths
import UV.WilsonChargeFourierMarks

/-! Spatial moments of all actual oriented hops for almost every
prepared geometry and photon sample, simultaneously in the charge. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Matrix Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate Topology ENNReal
private abbrev M := normalizedTorusVolume

def preparedSlot (j : Fin 4) (b : Bool) (q : WilsonGeometry×Torus) : IntervalSlot :=
  (j,q.1.1,q.1.2 j, if b then q.2 else q.2-wilsonAxisDisplacement j (q.1.2 j))

theorem prepared_slot_measurable (j : Fin 4) (b : Bool) : Measurable (preparedSlot j b) := by
  have hl : Measurable (fun q : WilsonGeometry×Torus => q.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd
  apply measurable_const.prodMk
  apply measurable_fst.fst.prodMk
  apply hl.prodMk
  cases b
  · exact measurable_snd.sub ((axis_measurable j).comp (measurable_subtype_coe.comp hl))
  · exact measurable_snd

def preparedInterval (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample) (j : Fin 4) (b : Bool) (x : Torus) :=
  (if b then 1 else -1 : ℝ)*Z (preparedSlot j b (y.1,x)) y.2

theorem prepared_phase_readout (e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample) (j : Fin 4) (b : Bool) (x : Torus) :
    preparedPhase e Z y j b x=phaseMark 0 e (preparedInterval Z y j b x) := by
  cases b <;> simp [preparedPhase,preparedSlot,preparedInterval]

theorem prepared_interval_measurable {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (j : Fin 4) (b : Bool) :
    Measurable (fun z : PreparedSample×Torus => preparedInterval Z z.1 j b z.2) :=
  (hZ.comp (((prepared_slot_measurable j b).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)).const_mul _

private theorem rearrange (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ] (ν : Measure PhotonSample) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : PreparedSample×Torus => ((p.1.1,p.2),p.1.2)) ((ρ.prod ν).prod M) ((ρ.prod M).prod ν) := by
  exact ((measurePreserving_prodAssoc ρ M ν).symm).comp
    (((MeasurePreserving.id ρ).prod (Measure.measurePreserving_swap (μ:=ν) (ν:=M))).comp (measurePreserving_prodAssoc ρ ν M))

theorem prepared_spatial_moments {d : ℝ} (hd : 0<d) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) :
    let μ := ((normalizedReturn d).prod η).prod ν
    (∀ j b (n : ℕ), MemLp (fun q : PreparedSample×Torus => |preparedInterval Z q.1 j b q.2|^n) 2 (μ.prod M)) ∧
      ∀ᵐ y ∂μ, ∀ j b (n : ℕ), MemLp (fun x => |preparedInterval Z y j b x|^n) 2 M := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  intro μ
  have dp : MeasurePreserving (fun q : WilsonGeometry×Torus => q.1.1) (ρ.prod M) (normalizedReturn d) :=
    measurePreserving_fst.comp measurePreserving_fst
  have joint (j b) (n : ℕ) : MemLp (fun q : PreparedSample×Torus => |preparedInterval Z q.1 j b q.2|^n) 2 (μ.prod M) := by
    let c := fun _ : Unit => (if b then 1 else -1 : ℝ)
    let T := fun _ : Unit => preparedSlot j b
    have m := shared_line_moments hd hZ marg _ dp T (fun _ => prepared_slot_measurable j b) (fun _ _ => rfl) c (p:=2) (by norm_num) n
    apply (m.comp_measurePreserving (rearrange ρ ν)).ae_eq
    exact .of_forall (fun q => by simp [preparedInterval,dotProduct,c,T])
  refine ⟨joint,ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun b => ae_all_iff.mpr (fun n => ?_)))⟩
  have m := joint j b n
  have sq := m.integrable_sq
  filter_upwards [sq.prod_right_ae] with y hy
  have my : Measurable (fun x => |preparedInterval Z y j b x|^n) :=
    (((prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)).abs).pow_const _
  apply (memLp_two_iff_integrable_sq my.aestronglyMeasurable).mpr hy

end UV.WilsonCharge

import UV.ZeroBoxDerivedTrace

/-! Interchange the common fraction law with the charged integral,
including the piecewise-constant extension of a sampled loop.
The needed Fubini hypotheses follow from the absolute raw estimates
before the frequency integration, for both measures. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

def interpolation : Measure Time := segment.map clamp

instance interpolation_prob : IsProbabilityMeasure interpolation :=
  Measure.isProbabilityMeasure_map clamp_meas.aemeasurable

def law (L : Type) [Fintype L] := interpolation.prod (cube L)

instance law_prob : IsProbabilityMeasure (law L) := by
  unfold law
  infer_instance

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) {us : List L} (q : L → V)

theorem law_average (x : RootMomentum) (hn : us.Nodup)
    (hf : Integrable (fun s => closed H m u us (s,q) x) (law L)) :
    (∫ s,closed H m u us (s,q) x ∂law L)=density H m u us q x := by
  unfold law at hf ⊢
  rw [integral_prod _ hf]
  let g := fun r : Time => ∫ t,closed H m u us ((r,t),q) x ∂cube L
  have hg : AEStronglyMeasurable g (segment.map clamp) :=
    hf.integral_prod_left.aestronglyMeasurable
  change (∫ r,g r ∂segment.map clamp)=_
  rw [integral_map clamp_meas.aemeasurable hg,density]
  exact integral_congr_ae (.of_forall fun t => (radiate_eq H m u q x hn (clamp t)).symm)

variable {m} (hm : 0<m) [Nonempty ι]
include hm

theorem source_control (us : List L) :
    Measurable (fun z : Args L × RootMomentum => closed H m u us z.1 z.2) ∧
      ∃ A : ℝ,∀ s,Raw A (closed H m u us s) := by
  have h := (expression_jet hm (expression u H m us) 0).base
  exact ⟨(ct_loop_bounds (H:=H) (r:=lapse ∘ Prod.fst) (f:=closed H m u us)
    hm (lapse_meas.comp measurable_fst) (fun z => lapse_abs z.1) h).1,
    raw_control H hm (r:=lapse ∘ Prod.fst) (fun z => lapse_abs z.1) h⟩

theorem measured_loop (hn : us.Nodup) (f : RootMomentum → RootMomentum)
    (hf : Measurable f) (hcost : ∀ (A : ℝ) (F : RootMomentum → ℂ),Raw A F →
      Integrable (fun y => F (f y)) ∧ (∫ y,‖F (f y)‖)≤A) :
    Integrable (fun y => density H m u us q (f y)) ∧
    (∫ s,∫ y,closed H m u us (s,q) (f y) ∂volume ∂law L)=∫ y,density H m u us q (f y) := by
  obtain ⟨he,A,ha⟩ := source_control H u hm us
  let F : CTField (Args L) ℂ := fun z y => closed H m u us z (f y)
  have hf' : Measurable (fun z : Args L × RootMomentum => F z.1 z.2) :=
    he.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hi := uniform_joint (law L) (F:=F) hf' (fun z => hcost A _ (ha z)) q
  have heq : (fun y => ∫ s,F (s,q) y ∂law L)=ᵐ[volume]
      fun y => density H m u us q (f y) :=
    hi.prod_left_ae.mono fun y hy => law_average H m u q (f y) hn hy
  exact ⟨hi.integral_prod_right.congr heq,(integral_integral_swap hi).trans (integral_congr_ae heq)⟩

theorem continuum_law (hn : us.Nodup) :
    total (law L) (closed H m u us) q=∫ x,density H m u us q x :=
  (measured_loop H u q hm hn id measurable_id (fun _ _ h => ⟨h.joint,h.total⟩)).2

theorem box_law {d : ℝ} (hd : 0<d) (hs : d≤1) (hn : us.Nodup) :
    imageSum (law L) (closed H m u us) d q=boxIntegral d (density H m u us q) := by
  let f : RootMomentum → RootMomentum := fun y => (y.1,floorAt d y.2+0)
  have hf : Measurable f := measurable_fst.prodMk
    (((floor_meas d).comp measurable_snd).add measurable_const)
  obtain ⟨hi,he⟩ := measured_loop H u q hm hn f hf (fun _ _ h => h.grid d hd hs 0)
  obtain ⟨_,_,ha⟩ := source_control H u hm us
  rw [show boxIntegral d (density H m u us q)=∫ y,density H m u us q (f y) from
    (integral_prod_symm _ hi).symm,←he]
  exact integral_congr_ae (.of_forall fun s =>
    (integral_prod_symm _ ((ha (s,q)).grid d hd hs 0).1).symm)

end UV.BoxLimit.Source

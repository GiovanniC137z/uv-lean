import UV.ZeroShellAction
import UV.ZeroShellContinuous

/-! Strong continuity in translations and in the Lorentz transformation. Parameters are arbitrary first-countable charts with continuous inverse action on the locked plane. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

instance shell_compact : LocallyCompactSpace Vel := shell_closed.locallyCompactSpace
instance shell_complete : CompleteSpace Vel := shell_closed.isComplete.completeSpace_coe

variable {Z : Type*} [TopologicalSpace Z] (a : Z → W) (A : Z → Lorentz)
  (ha : Continuous a) (hA : Continuous (fun p : Z × W => (A p.1).back.L p.2))

include hA

theorem velocity_family :
    Continuous (fun p : Z × Vel => (A p.1).back.act p.2) :=
  (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem frame_family (v : Vel) :
    Continuous (fun p : Z × Spatial => rotation (A p.1).back v p.2) := by
  have hv : Continuous (fun z => (A z).back.act v) :=
    (velocity_family A hA).comp (continuous_id.prodMk continuous_const)
  have hi : Continuous (fun p : Z × Spatial => restEmbed p.2) :=
    continuous_const.prodMk continuous_snd
  exact (frame_cont.comp ((hv.comp continuous_fst).prodMk
    (hA.comp (continuous_fst.prodMk
      (frame_cont.comp (continuous_const.prodMk hi)))))).snd

theorem shift_family {f : Z → Packets} (hf : Continuous f) :
    Continuous (fun z => shift (A z) (f z)) := by
  have hg : Continuous (fun z => (⟨(A z).back.act,(A z).back.act_cont⟩ : C(Vel,Vel))) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (velocity_family A hA)
  exact hf.compMeasurePreservingLp hg (fun z => (A z).back.invariant) (by norm_num)

variable {gap : ℝ} (D : Massive Internal gap)

include ha

theorem Massive.boost_family (v : Vel) (x : Internal) :
    Continuous (fun z => (D.boost (a z) (A z)).op v x) := by
  have hs : Continuous (fun z => internal (rotation (A z).back v) x) :=
    internal_cont (fun z => rotation (A z).back v) (frame_family A hA v) continuous_const
  have ht : Continuous (fun z => form (a z) v.val) := form_cont.comp (ha.prodMk continuous_const)
  change Continuous (fun z => D.U (form (a z) v.val) (internal (rotation (A z).back v) x))
  exact continuous_apply_pair (fun t u => D.U t u) D.action_cont ht hs

theorem Massive.strong_action [FirstCountableTopology Z] {f : Z → Packets}
    (hf : Continuous f) :
    Continuous (fun z => D.act (a z) (A z) (f z)) :=
  Family.strong shellMeasure (fun z => D.boost (a z) (A z)) (D.boost_family a A ha hA)
    (shift_family A hA hf)

omit hA ha in
theorem Massive.trans_cont (f : Packets) :
    Continuous (fun x => D.act x standard f) :=
  D.strong_action id (fun _ => standard) continuous_id continuous_snd continuous_const

end UV.MassShell
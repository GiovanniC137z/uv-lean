import UV.HeatBulkMirrorCell

/-! Mirrored cubatures with exactly equal atom masses, including zero-weight cells. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Mirror
variable {R:ℝ} (hr:0<R)

open Metric
variable {I:Type} {ε:ℝ}
structure Full (hr:0<R) (ε:ℝ) (I:Type) extends Partition (frame hr) ε I where
  close:∀ x∈cell R,dist x (pt (pick x))≤ε

theorem cover (he:0<ε):
    ∃ s:Finset V,Nonempty (Full hr ε s):=by
  obtain ⟨s,hs⟩:=(compact R).elim_finite_subcover (fun x:V=>ball x ε)
    (fun _=>isOpen_ball) (fun x _=>mem_iUnion.mpr ⟨x,mem_ball_self he⟩)
  obtain ⟨f,hf,hg,h⟩:=finite_choice s ε
  let pick:=fun x=>(⟨f x,hg x⟩:↥(insert 0 s))
  have c:∀ x∈cell R,dist x (pick x).val≤ε:=by
    intro x hx
    obtain ⟨v,hv,hx'⟩:=mem_iUnion₂.mp (hs hx)
    exact h x v hv (mem_ball.mp hx')
  refine ⟨insert 0 s,⟨⟨⟨Subtype.val,pick,?_,fun x hx=>c x (incl hr hx)⟩,c⟩⟩⟩
  intro i
  simp only [Subtype.ext_iff,pick]
  exact hf (measurableSet_singleton _)

variable {hr} (P:Full hr ε I)
def back : Partition (frame hr) ε I where
  pt i:=mirror R (P.pt i)
  pick x:=P.pick (mirror R x)
  meas i:=(preserves hr).measurable (P.meas i)
  near x h:=by
    have z:=P.close _ (reflect R x (incl hr h))
    rw [dist_eq_norm] at *
    unfold mirror at *
    rw [show x-(WithLp.toLp 2 (top R)-P.pt (P.pick (WithLp.toLp 2 (top R)-x)))=
      -((WithLp.toLp 2 (top R)-x)-P.pt (P.pick (WithLp.toLp 2 (top R)-x))) by abel,norm_neg]
    exact z

theorem mass (i:I):amount (back P) i=amount P.toPartition i:=
  congrArg ENNReal.toReal ((preserves hr).measure_preimage (atom_meas P.toPartition i).nullMeasurableSet)

end Mirror
end Volume
end UV.HeatBulk

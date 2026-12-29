import UV.CriticalWilsonInput

/-! The deterministic shift enters at the boundary and is harmonically damped exactly once. The undamped probe continues to use the original boundary sample. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}
variable {D}
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)

open UV.HeatLinkProbe UV.HeatLinkGround
namespace Input
variable (P:Input D I)
def background (b:E) (k:MeanZeroMode):V:=∑ i,b i • P.shift i k

theorem related (b:E):Transverse D (P.background b):=by
  intro k
  simp [background,inner_sum,inner_smul_right,show ∀ i,⟪D.mom k,P.shift i k⟫=0 from fun i=>P.tr i k]

theorem moved (b:E):P.family.move b=lift D (P.background b):=by
  funext j
  have h:(P.background b j.1) j.2.2=∑ i,b i*P.shift i j.1 j.2.2:=by
    rw [←axis_val j.2.2 (P.background b j.1),background,inner_sum]
    simp only [inner_smul_right,axis_val]
  simp only [Family.move,Tame.mix,Finset.sum_apply,family,Pi.smul_apply,smul_eq_mul,lift,
    h]
  split
  · rw [Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>mul_left_comm _ _ _
  simp

theorem boundary_move (b:E) (X:Sample) (k:MeanZeroMode):
    boundary D k (X+P.family.move b)=boundary D k X+P.background b k:=by
  have d:WithLp.toLp 2 (fun i=>(X+P.family.move b) (slot k i))=
      WithLp.toLp 2 (fun i=>X (slot k i))+WithLp.toLp 2 (fun i=>P.family.move b (slot k i)):=rfl
  rw [boundary,d,map_add,smul_add]
  apply congrArg (boundary D k X+·)
  change boundary D k (P.family.move b)=P.background b k
  rw [P.moved];exact (P.related b).lift_boundary k

theorem before_readout (b:E) {X:Sample} (hx:X∈regularSet) (r s:ℝ) (hr:0<r) (x:V) (j:Fin 4):
    HasSum (fun k:MeanZeroMode=>exp (-r*‖D.mom k‖)*P.background b k j*(s*wave k ⟪D.mom k,x⟫))
      (FlatPhoton.field D s r (X+P.family.move b) x j - FlatPhoton.field D s r X x j):=by
  convert (field_series D hr s j (X+P.family.move b) x).sub (field_series D hr s j X x) using 1
  funext k
  simp only [FlatPhoton.read,sample,if_pos hx,if_pos ((P.family.move_ok b).regular hx),boundary_axis,
    P.boundary_move,PiLp.add_apply]
  ring

end Input

end Modes
end UV.CriticalWilson

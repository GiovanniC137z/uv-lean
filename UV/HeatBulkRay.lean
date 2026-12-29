import UV.HeatBulkSymmetry

/-! Linear functional of the actual simulation variables read out by a Wilson line along one displacement. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open PhotonLimit UV.RelativeSoft.Chord Fluctuation
variable {I:Type} [Fintype I] (k:I→MeanZeroMode)

omit [Fintype I] in
theorem input_smul (X:Slots I→ℝ) (t:ℝ) (i:I):input (t • X) i=t • input X i:=by ext;rfl

theorem scale (X:Slots I→ℝ) (t:ℝ) (p:V):
    (finiteField hr a k (t • X)).A p=t • (finiteField hr a k X).A p:=by
  simp only [finiteField,waves,wave,feeds,input_smul,loadMode,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (_ / _) t,smul_comm (shape ..) t]

def strand (a:ℝ) (p z:V):(Slots I→ℝ)→ₗ[ℝ]ℝ where
  toFun X:=line (finiteField hr a k X).A p z
  map_add' X Y:=line_plus (finite_add hr a k X Y) p z
  map_smul' t X:=by
    simp only [line,scale,real_inner_smul_right,intervalIntegral.integral_const_mul,
      RingHom.id_apply,smul_eq_mul]

open scoped Classical
def reads (a:ℝ) (p z:V) (i:Slots I):=strand hr k a p z (Pi.single i 1)
theorem readout (X:Slots I→ℝ) (p z:V):
    line (finiteField hr a k X).A p z=pairing (reads hr k a p z) X:=by
  have t:(∑ i,X i • (Pi.single i 1:Slots I→ℝ))=X:=by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  change strand hr k a p z X=_
  conv_lhs=>rw [←t,map_sum]
  simp only [map_smul,smul_eq_mul,pairing,reads]
  exact Finset.sum_congr rfl fun _ _=>mul_comm ..

end Volume
end UV.HeatBulk

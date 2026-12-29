import UV.CriticalWilsonWickLaw
import UV.CriticalWilsonFieldWindow

/-! Convert the finite transverse projection of a real Maxwell field to the positive character convention of the Wilson mark, preserving both quadratures and the unit frame. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (t:DepthPoint)

open scoped RealInnerProductSpace

variable (S:Finset MeanZeroMode)

def physical (i:Letter S):NormalReciprocalLattice B.D.reciprocal:=CellSpectrum.momentum B.D i.2.val.val
def weight (X:Sample) (i:Letter S):ℂ:=
  ((B.s*exp (-t.val*‖B.D.mom i.2.val‖):ℝ):ℂ)*leg B.D i.2.val (axisOf S i) (sample X)

theorem character (D:ChordFrame) (k:MeanZeroMode) (x:V):
    (wave k ⟪D.mom k,x⟫:ℂ)=
      quadrature k true * HeatLinkMarks.phase (D.mom k) x+
      quadrature k false * HeatLinkMarks.phase (D.mom (reflectMode k)) x:=by
  rw [mom_neg,HeatLinkMarks.phase,HeatLinkMarks.phase,inner_neg_right,real_inner_comm]
  unfold quadrature wave
  by_cases h:0<k.val (firstActive k)
  · simp only [h,if_true,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg]
    ring
  simp only [h,if_false,if_true,Bool.false_eq_true,Complex.ofReal_mul,Complex.ofReal_sin,
    Complex.ofReal_neg,Complex.sin]
  ring

theorem characters (X:Sample):
    PlaneField (B.held t (truncate (symmetricModes S) X)) (axisOf S) (B.physical S)
      (B.weight t S X):=by
  intro x z
  change (⟪z,B.A t (truncate (symmetricModes S) X) x⟫:ℂ) = _
  rw [PiLp.inner_apply,Complex.ofReal_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=>?_
  have he:⟪z,(osAxis i).val⟫=z i:=by simp [osAxis,EuclideanSpace.inner_single_right]
  rw [RCLike.inner_apply,conj_trivial,B.held_sum,←Finset.sum_coe_sort]
  simp only [axisOf,he,physical,CellSpectrum.momentum_value,Complex.ofReal_mul,Complex.ofReal_sum,
    Finset.sum_mul,character,mul_add,add_mul]
  rw [turn_sum S]
  apply Finset.sum_congr rfl
  intro k _
  have hk:(reversal S k).val=reflectMode k.val:=rfl
  simp only [hk,reflect_twice,weight,axisOf,FlatPhoton.read,mom_neg,norm_neg,
    Complex.ofReal_mul,leg]
  ring

end Chords
end UV.CriticalWilson

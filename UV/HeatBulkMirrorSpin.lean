import UV.HeatBulkMirrorCell
import UV.HeatBulkReversal

/-! Under inversion of the connection each oriented phase is preserved, while its spin kernel changes sign. The determinant norm is unchanged by skew adjunction. -/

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
open FiniteHop Matrix UV.RelativeSoft.Chord
variable {a m:ℝ} (ha:0<a) (hm:0<m) (e:ℝ) {F G:Connection (frame hr)}
    (v:∀ x,G.A (-x)= -F.A x)

theorem radial_neg {I:Type} [Fintype I] [DecidableEq I] {A:Mat I} (h:Skew A):
    radial (-A) 1=radial A 1:=by
  have e:Aᴴ= -A:=by ext i j:1;exact h i j
  have s:(1+A)ᴴ=1+ -A:=by rw [conjTranspose_add,conjTranspose_one,e]
  simp only [radial,compressedPencil,Complex.ofReal_one,one_smul,←s,det_conjTranspose,
    norm_star]

include v
theorem lift (x z:V) (i j:Fin 4):
    liftedEntry a e G.A (-x) (-z) i j= -liftedEntry a e F.A x z i j:=by
  have t:chordPhase e G.A (-x) (-z)=chordPhase e F.A x z:=by
    simp only [chordPhase,smul_neg,←neg_add,v,inner_neg_left,inner_neg_right,neg_neg]
  have s:spinKernel a (-z)= -spinKernel a z:=by
    rw [spinKernel_negative_adjoint,spinKernel,conjTranspose_smul,UV.FurtherOptical.slash_adjoint]
    simp
  rw [liftedEntry,liftedEntry,t,s,neg_apply,mul_neg]

include ha in
theorem entry (x y:V) (i j:Fin 4):
    endpointSpin (frame hr) a e G.A (-x) (-y) (i,j)=
      -endpointSpin (frame hr) a e F.A x y (i,j):=by
  rw [entry_sum _ ha,entry_sum _ ha,←tsum_neg]
  rw [←(Equiv.neg (Net (frame hr))).tsum_eq (f:=fun w:Net (frame hr)=>
    liftedEntry a e G.A (-x) ((w:V)+(-y- -x)) i j)]
  apply tsum_congr
  intro w
  rw [Equiv.neg_apply,Submodule.coe_neg,show -(w:V)+(-y- -x)= -((w:V)+(y-x)) by abel]
  exact lift hr e v _ _ _ _

end Mirror
end Volume
end UV.HeatBulk

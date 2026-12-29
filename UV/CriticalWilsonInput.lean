import UV.CriticalWilsonLift

/-! Finite families need no common Fourier cutoff. A background is a real mean-zero transverse field, and the linear probe need not itself be transverse. -/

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

structure Input (D:ChordFrame) (I:Type) where
  shift:I→Data
  probe:I→Data
  c:I→ℂ
  sr:∀ i,Rapid D (shift i)
  pr:∀ i,Rapid D (probe i)
  tr:∀ i,Transverse D (shift i)

namespace Input
variable (P:Input D I)

def family:Family I:=⟨fun i=>lift D (P.shift i),fun i=>current D (P.probe i),P.c,
  fun i=>(P.sr i).lift_ok,fun i=>(P.pr i).current_ok⟩

def Finite:Prop:=∀ i,∃ S:Finset MeanZeroMode,∀ k,k∉S→P.shift i k=0 ∧ P.probe i k=0

omit [Fintype I] in
theorem fixed (a:P.Finite):P.family.Fixed D:=by
  intro i
  obtain ⟨S,b⟩:=a i
  constructor
  · change Fourier D (fun X=>(linear (lift D (P.shift i)) X:ℂ))
    rw [(P.tr i).lift_current]
    exact finite_current (s:=S) (fun k hk=>by rw [dual,(b k hk).1,smul_zero])
  exact finite_current (s:=S) (Y:=P.probe i) (fun k hk=>(b k hk).2)

omit [Fintype I] in
theorem external_leg (i:I) (X:Sample):
    HasSum (fun k=>⟪P.probe i k,boundary D k (sample X)⟫)
      (linear (P.family.P i) X):=(P.pr i).read_current X

omit [Fintype I] in
theorem inverse_covariance (i:I) (X:Sample):
    HasSum (fun k:MeanZeroMode=>‖D.mom k‖^2*⟪P.shift i k,boundary D k (sample X)⟫)
      (2*linear (P.family.H i) X):=by
  change HasSum _ (2*linear (lift D (P.shift i)) X)
  rw [(P.tr i).lift_current]
  convert ((P.sr i).dual_ok.read_current X).mul_left 2 using 1
  funext k
  rw [dual,real_inner_smul_left];ring

end Input

end Modes
end UV.CriticalWilson

import UV.HeatBulkSymmetry

/-! Identify the mixed logarithmic difference exactly. Reversal interchanges the two test signs and leaves the centered expression invariant. -/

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
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (X:Ω→Slots I→ℝ)
   (u:Slots I→ℝ)

def base (X:Ω→Slots I→ℝ) (x:Ω) (s:Fluctuation.Sign):=finiteField hr a k (signed (X x) s)

def J (ha:0<a) (e m:ℝ) (t:ℝ) (x:Ω):=
  Fluctuation.mixed (Fluctuation.response ha m e (base (a:=a) hr k X)
    (directions (a:=a) hr k X (t • u)) (directions (a:=a) hr k X (-(t • u))) x)

omit [MeasurableSpace Ω] in
include hR in
theorem J_eq (m t:ℝ) (x:Ω):
    J hr k X u ha e m t x=2*(delta (logProjected hr ha e m k) (X x) u t-
      delta (logProjected hr ha e m k) 0 u t):=by
  let F:=logProjected hr ha e m k
  let r:=t • u
  have a:F (-X x+r)=F (X x-r):=by rw [show -X x+r= -(X x-r) by abel];exact even hr hR ha e k m _
  have b:F (-X x+ -r)=F (X x+r):=by rw [show -X x+ -r= -(X x+r) by abel];exact even hr hR ha e k m _
  let D:=fun z=>F (z+r)-F z+(F (z+ -r)-F z)
  change (D (X x)-D 0)+(D (-X x)-D 0)=
    2*((F (X x+r)+F (X x-r)-2*F (X x))-(F (0+r)+F (0-r)-2*F 0))
  have g:F (-X x)=F (X x):=even hr hR ha e k m (X x)
  simp only [D,a,b,g,sub_eq_add_neg]
  ring

theorem power_smul {L:Type} [Fintype L] (v:L→ℝ) (t:ℝ):power (t • v)=t^2*power v:=by
  simp only [power,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

end Volume
end UV.HeatBulk

import UV.CriticalWilsonEndpoint
import UV.CriticalWilsonGradientRoom
import UV.CriticalWilsonUniformNet
import UV.ZeroFlatHeatLaw
import UV.ZeroJetIntegral

/-! The original charged source before Maxwell averaging, on an arbitrary locked Euclidean period cell. One positive radial sample is shared by the photon readout and the charged width. -/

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

structure Chords where
  D : ChordFrame
  α : ℝ
  hα : 0<α
  m : ℝ
  hm : 0<m
  s : ℝ

namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)

def σ (t:DepthPoint):=HeatLinkMarks.width B.α t
def A (t:DepthPoint) (X:Sample):=FlatPhoton.field B.D B.s t.val X
theorem pos (t:DepthPoint):0<B.σ t:=width_pos _ _
theorem small (t:DepthPoint):B.σ t≤1:=width_le_one B.hα.le _
theorem square (t:DepthPoint):(B.σ t)^2=t.val^B.α:=sq_sqrt (rpow_nonneg t.property.1.le _)
theorem width_eq (t:DepthPoint):B.σ t=t.val^(B.α/2):=by
  rw [σ,HeatLinkMarks.width,Real.sqrt_eq_rpow,←rpow_mul t.property.1.le]
  congr 1
  ring

theorem smooth (t:DepthPoint) (X:Sample):ContDiff ℝ ∞ (B.A t X):=
  FlatPhoton.smooth B.D B.s t.property.1 X
theorem per (t:DepthPoint) (X:Sample):LatticePeriodic B.D.basis (B.A t X):=
  FlatPhoton.periodic _ _ _ _

def det (t:DepthPoint) (X:Sample) (e:ℝ):ℝ:=
  heatWeight B.D t.property.1 (B.pos t) B.s e B.m X
def rawSource (t:DepthPoint) (X:Sample) (e:ℝ):ℂ:=
  B.det t X e * HeatLinkMarks.openMinor (B.pos t) B.hm e (B.smooth t X).continuous (B.per t X) v w

theorem det_one (t:DepthPoint) (X:Sample) (e:ℝ):1≤B.det t X e:=
  (heat_bounds B.D t.property.1 (B.pos t) B.hm B.s e X).1

theorem raw_empty (t:DepthPoint) (X:Sample) (e:ℝ):
    B.rawSource (l:=0) Fin.elim0 Fin.elim0 t X e=B.det t X e:=by
  simp [rawSource,HeatLinkMarks.openMinor]

theorem raw_meas (e:ℝ):
    Measurable (fun z:DepthPoint × Sample=>B.rawSource v w z.1 z.2 e):=by
  have hw:Measurable (fun z:DepthPoint × Sample=>B.σ z.1):=by
    unfold σ HeatLinkMarks.width
    fun_prop
  have ha:Measurable (Function.uncurry (fun z:DepthPoint × Sample=>B.A z.1 z.2)):=field_joint_measurable B.D B.s
  have hd:Measurable (fun z:DepthPoint × Sample=>B.det z.1 z.2 e):=
    vacuum_parameter B.D.basis hw (fun z=>B.pos z.1) (measurable_const (a:=e)) B.m
      ha (fun z=>(B.smooth z.1 z.2).continuous) (spinBasis B.D 2)
  exact (Complex.continuous_ofReal.measurable.comp hd).mul
    (open_minor_parameter B.D.basis hw (fun z=>B.pos z.1) (measurable_const (a:=e)) B.hm ha
      (fun z=>(B.smooth z.1 z.2).continuous) (fun z=>B.per z.1 z.2) v w)

end Chords
end UV.CriticalWilson

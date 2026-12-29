import UV.MagneticConversionNumber
import UV.MagneticConversionSeparate

/-! Adjoint tests isolate only the bounded remaining count row before any summation. No boundedness of the full annihilator is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
variable {α:Type} [MeasurableSpace α] {ν:Measure α}
  {F:Free μ} {B:Chart μ η} {K:Core F B} {j:Kind}
local notation "π₀" => mom.prod ν
namespace Removal
variable (A:Removal K j ν)
variable [SFinite ν] (D:Channel ν) (u:Ratio Λ)


def Compatible:Prop:=∀ v∈K.D,D.packet (A.atSlot v)

def localValue (v:X):=D.readout B u (A.atSlot v)

variable {A D} (p:A.Compatible D)
include p
omit [SFinite ν] in
theorem Compatible.mem {v:X} (h:v∈K.D) (k:ℕ):D.packet (A.finite k v):=by
  obtain ⟨m,r,b,q⟩:=p v h
  refine ⟨m.continuousLinearMap_comp (B.cut k),r,b,fun z e=>q _ ?_⟩
  intro d;exact e (by rw [finite,d,map_zero])

theorem Compatible.trunc {v:X} (h:v∈K.D) (k:ℕ):
    B.cut k (A.localValue D u v)=D.readout B u (A.finite k v):=by
  rw [localValue,Channel.readout,Channel.readout,←(B.cut k).integral_comp_comm (D.raw_mem B u (p v h))]
  apply integral_congr_ae;filter_upwards with x
  rw [Channel.raw,Channel.raw,map_smul,Chart.cut,B.commute];rfl

omit [SFinite ν] p in
theorem finite_shift {v:X} (h:v∈K.D) (k:ℕ) (c:S):
    A.finite k (F.U c v)=Channel.slide F c (A.finite k v):=by
  funext z
  rw [finite,A.shift _ h,Channel.slide,map_smul,cut_U (K:=K),Channel.slide,finite]

theorem Compatible.tested {v:X} (h:v∈K.D) {k:ℕ} {w:X} (q:B.cut k w=w):
    ⟪w,A.localValue D u v⟫=⟪w,D.readout B u (A.finite k v)⟫:=by
  rw [←p.trunc u h k,Chart.cut,B.swap]
  exact congrArg (fun x:X=>⟪x,A.localValue D u v⟫) q.symm


end Removal
end UV.Conversion

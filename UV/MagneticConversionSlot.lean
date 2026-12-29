import UV.MagneticConversionTest

/-! Packet domain and linearity for each complete removal channel, with the actual normal multiplication evaluated after the momentum-dependent annihilation. -/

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
variable {A D} (p:A.Compatible D)
include p


theorem Compatible.packet_mem [SecondCountableTopology (Lp ℂ 2 μ)] {v:X} (h:v∈K.D):
    MemLp (fun c=>A.localValue D u (F.U c v)) 2 volume:=by
  simp_rw [localValue,A.shift v h]
  exact D.domain B u F (p v h)

theorem Compatible.add {v w:X} (h:v∈K.D) (e:w∈K.D):
    A.localValue D u (v+w)=A.localValue D u v+A.localValue D u w:=by
  rw [localValue,localValue,localValue,show A.atSlot (v+w)=(fun z=>A.atSlot v z+A.atSlot w z)
    from funext (A.linear v w h e),D.readout_add B u (p v h) (p w e)]

omit p [SFinite ν] in
theorem scale_row (A:Removal K j ν) (D:Channel ν) (r:ℂ) {v:X} (h:v∈K.D):
    A.localValue D u (r • v)=r • A.localValue D u v:=by
  rw [localValue,localValue,show A.atSlot (r • v)=(fun z=>r • A.atSlot v z)
    from funext (A.scale r v h),D.readout_smul]

omit p [SFinite ν] in
theorem kill (A:Removal K j ν) (D:Channel ν):A.localValue D u K.vac=0:=by
  simp [localValue,Channel.readout,Channel.raw,A.empty]


end Removal
end UV.Conversion

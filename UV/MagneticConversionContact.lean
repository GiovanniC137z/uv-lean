import UV.MagneticConversionExternal
import UV.MagneticConversionMatrixElement

/-! The exact vacuum-to-vector polynomial for the shifted conversion square. The second derivative retains the classical contact from both sides of that same square. -/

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
open ProbabilityTheory
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
namespace Model
variable (M:Model K)


def gates (f:VectorPacket) (i:Fin 3) (v:X) (c:S):=M.Z.shift (f i) c v
def amplitudes (i:Fin 3) (v:X) (c:S):=M.matter.together M.light i (F.U c v)
def turned (f:VectorPacket) (t:ℝ) (i:Fin 3) (v:X) (c:S):=M.amplitudes i v c+(t:ℂ) • M.gates f i v c

def element (κ:ℝ) (f:VectorPacket) (v:X) (t:ℝ):ℂ:=(κ:ℂ)*∑ i,pair
  (M.turned f t i K.vac) (M.turned f t i v)
def contact (κ:ℝ) (f:VectorPacket) (v:X):ℂ:=(κ:ℂ)*∑ i,pair (M.external f i) (M.gates f i v)

theorem no_field (i:Fin 3) (c:S):M.amplitudes i K.vac c=0:=by
  rw [amplitudes,K.still]
  simp [ChannelSet.together,ChannelSet.value,Removal.kill]

variable [SecondCountableTopology (Lp ℂ 2 μ)]
theorem amp_mem (i:Fin 3) {v:X} (h:v∈K.D):MemLp (M.amplitudes i v) 2 volume:=
  ((M.matter.ok i).packet_mem M.matter.ratio h).add ((M.light.ok i).packet_mem M.light.ratio h)

theorem turn_mem {f:VectorPacket} (p:∀ i,Packet (f i)) (t:ℝ) (i:Fin 3) {v:X} (h:v∈K.D):
    MemLp (M.turned f t i v) 2 volume:=
  (M.amp_mem i h).add ((M.Z.shift_mem (p i) v).const_smul (t:ℂ))

theorem one_contact {f:VectorPacket} (p:∀ i,Packet (f i)) (t:ℝ) (i:Fin 3) {v:X} (h:v∈K.D):
    pair (M.turned f t i K.vac) (M.turned f t i v)=
      (t:ℂ)*pair (M.external f i) (M.amplitudes i v)+(t:ℂ)^2*pair (M.external f i) (M.gates f i v):=by
  have a:MemLp (M.external f i) 2 volume:=
    (M.Z.source_test (packet_int (p i)) (packet_mem (p i)) 1).1
  have b:MemLp (M.gates f i v) 2 volume:=M.Z.shift_mem (p i) v
  have e (c:S):M.turned f t i K.vac c=(t:ℂ) • M.external f i c:=by
    rw [turned,M.no_field,zero_add,gates,M.Z.shift_vacuum];rfl
  unfold pair
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add ((spatial_cs a (M.amp_mem i h)).1.const_mul (t:ℂ))
      ((spatial_cs a b).1.const_mul ((t:ℂ)^2))]
  apply integral_congr_ae;filter_upwards with c
  rw [e,turned,inner_smul_left,Complex.conj_ofReal,inner_add_right,inner_smul_right]
  ring

theorem response_eq {f:VectorPacket} (p:∀ i,Packet (f i)) (κ:ℝ) {v:X} (h:v∈K.D) (t:ℝ):
    M.element κ f v t=(t:ℂ)*M.matter.Response M.light (M.external f) κ v+
      (t:ℂ)^2*M.contact κ f v:=by
  rw [element,ChannelSet.Response,contact]
  simp_rw [M.one_contact p t _ h]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold amplitudes;ring


end Model
end UV.Conversion

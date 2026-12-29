import UV.MagneticConversionCone
import UV.MagneticConversionSlot
import UV.MagneticConversionAdjoint

/-! The two annihilators are added before taking the graph closure. The cross term, both diagonal terms and the quadratic source contact therefore belong to the same action. -/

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
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
  {α β:Type} [MeasurableSpace α] [MeasurableSpace β] {ν:Measure α} {σ:Measure β}

structure ChannelSet (K:Core F B) (j:Kind) (ν:Measure α) where
  row:Removal K j ν
  rule:Fin 3→Channel ν
  ratio:Ratio Λ
  ok:∀ i,row.Compatible (rule i)

namespace ChannelSet
variable (P:ChannelSet K .pair ν) (Y:ChannelSet K .light σ)
  [SFinite ν] [SFinite σ] [SecondCountableTopology (Lp ℂ 2 μ)]

def value {j:Kind} (A:ChannelSet K j ν) (i:Fin 3) (v:X):=
  A.row.localValue (A.rule i) A.ratio v

def together (i:Fin 3) (v:X):=P.value i v+Y.value i v

def samples:Samples F where
  D:=K.D
  dense:=K.dense
  stable:=K.stable
  free:=K.free
  O:=P.together Y
  add:=by
    intro i v w a b
    unfold together value
    rw [(P.ok i).add P.ratio a b,(Y.ok i).add Y.ratio a b]
    abel
  smul:=by
    intro i r v a
    unfold together value
    rw [P.row.scale_row P.ratio (P.rule i) r a,Y.row.scale_row Y.ratio (Y.rule i) r a,smul_add]
  local_test:=by
    intro i v w m e p
    apply B.separate P.ratio Y.ratio
    intro n z h a b
    have q:=((P.ok i).limit P.ratio h a m e).add ((Y.ok i).limit Y.ratio h b m e)
    rw [add_zero] at q
    refine tendsto_nhds_unique (tendsto_const_nhds.inner p) ?_
    simp only [together,value,inner_add_right]
    exact q
  packet:=fun i v a=>((P.ok i).packet_mem P.ratio a).add ((Y.ok i).packet_mem Y.ratio a)

def interaction (κ:ℝ):Interaction F (Triple μ):=(P.samples Y).conversion (√κ:ℂ)

theorem exact_vacuum (κ:ℝ):(P.interaction Y κ).H K.vac 0 ∧ ∀ c,F.U c K.vac=K.vac:=by
  refine ⟨(P.interaction Y κ).vacuum K.ground ?_,K.still⟩
  apply (P.samples Y).empty _ (show K.vac∈K.D from K.empty) K.still
  intro i;change P.together Y i K.vac=0
  simp [together,value,Removal.kill]

theorem bare_square (κ:ℝ) (p:0≤κ) {v:X} (h:v∈K.D) {w:Triple μ}
    (m:(v,w)∈(P.interaction Y κ).graph):
    ‖w‖^2=κ*∑ i,∫ c:S,‖P.value i (F.U c v)+Y.value i (F.U c v)‖^2:=by
  have e:=(P.samples Y).form_value (√κ:ℂ) (show v∈(P.samples Y).D from h) (w:=w) m
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt p] at e
  exact e

end ChannelSet
end UV.Conversion

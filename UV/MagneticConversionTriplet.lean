import UV.MagneticConversionMean

/-! A spin-triplet packet singles out one transverse component. The outgoing normal vector is measured at the actual pair width, before any vacuum projection. -/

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


def Pure (v:X) (f:S→ℂ) (i:Fin 3):Prop:=
  (∀ x,M.P.atSlot v x=(dualSpin i x.2.2*f x.1*relC x.2.1) • K.vac) ∧
    ∀ x,M.Y.atSlot v x=0

theorem make {f:S→ℂ} (h:Packet f) (i:Fin 3):∃ v∈K.D,M.Pure v f i:=
  M.create _ _ _ h rel_packet

def incident (v:X) (i:Fin 3) (c:S) (x:S×S×Spin):=
  (pairRule M.Z.length i).raw B (M.Z.relative 2) (M.P.atSlot (F.U c v)) x

theorem incident_eq {f:S→ℂ} {v:X} {i:Fin 3} (m:v∈K.D) (h:M.Pure v f i)
    (j:Fin 3) (c k l:S) (s:Spin):
    M.incident v j c (k,l,s)=
    (triplet j s*dualSpin i s) • (osc k c • (f k • (relC l • M.Z.measured k l))):=by
  unfold incident
  rw [Channel.raw,M.P.shift _ m,Channel.slide,h.1,map_smul (F.U c),K.still]
  change triplet j s • B.act (M.Z.heatPair k l)
    (osc k c • ((dualSpin i s*f k*relC l) • K.vac))=_
  simp only [map_smul,Local.measured,smul_smul]
  congr 1;ring

theorem combine {f:S→ℂ} {v:X} {i:Fin 3} (m:v∈K.D) (h:M.Pure v f i)
    (j:Fin 3) (c k l:S):
    (∫ s,M.incident v j c (k,l,s) ∂Measure.count)=
    (if j=i then osc k c • (f k • (relC l • M.Z.measured k l)) else 0):=by
  rw [integral_count]
  simp_rw [M.incident_eq m h]
  rw [←Finset.sum_smul,spin_extract]
  split <;>simp


end Model
end UV.Conversion

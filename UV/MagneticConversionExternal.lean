import UV.MagneticConversionTestSlot

/-! Source shifts on arbitrary input states and on the vacuum. The same local field is used in the annihilation amplitude and in the source contact. -/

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
namespace Local
variable (Z:Local K)


def shift (f:S→ℂ) (c:S) (v:X):=back (Z.sourceAmp f (F.U c v)) c
theorem shift_vacuum (f:S→ℂ) (c:S):Z.shift f c K.vac=Z.classical f c:=by
  rw [shift,K.still];rfl

theorem shift_eq {f:S→ℂ} (p:Packet f) (c:S) (v:X):
    Z.shift f c v=Z.leg.readout B (Z.relative 1) (Channel.slide F c (input f v)):=by
  have m:=Z.leg.raw_mem B (Z.relative 1) (Z.leg.slide_packet F c (Z.input_packet p v))
  rw [shift,back,Channel.readout,integral_prod _ m]
  apply integral_congr_ae
  filter_upwards with k
  erw [integral_dirac]
  rw [Channel.raw,Channel.slide,input,map_smul (F.U c),map_smul,map_smul]
  change osc k c • (f k • B.act (Z.poisson k) (F.U c v))=
    (1:ℂ) • (osc k c • (f k • B.act (Z.poisson k) (F.U c v)))
  rw [one_smul]

theorem shift_mem [SecondCountableTopology (Lp ℂ 2 μ)] {f:S→ℂ} (p:Packet f) (v:X):
    MemLp (fun c=>Z.shift f c v) 2 volume:=by
  simp_rw [Z.shift_eq p]
  exact Z.leg.domain B (Z.relative 1) F (Z.input_packet p v)

theorem longitudinal (h:S→ℂ) (i:Fin 3) (c:S) (v:X):
    Z.shift (magnetic Z.L (gradient h) i) c v=0:=by
  simp [shift,gauge_zero,back,sourceAmp]


end Local
end UV.Conversion

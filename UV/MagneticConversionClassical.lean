import UV.MagneticConversionNegative
import UV.MagneticConversionMeasurable

/-! Fourier multiplier of the real external magnetic probe. The input f is the measured component of curl b divided by L, before the Poisson convolution. -/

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


def photonD (p:S):=Z.L*‖p‖
theorem photon_nn (p:S):0≤Z.photonD p:=mul_nonneg Z.length.le (norm_nonneg _)
theorem photon_m:Measurable Z.photonD:=by unfold photonD;fun_prop

def poisson (p:S):=(Z.relative 1).actual (Z.photonD p) (Z.photon_nn p)

def sourceAmp (f:S→ℂ) (w:X) (p:S):=f p • B.act (Z.poisson p) w
def classical (f:S→ℂ) (c:S):=back (Z.sourceAmp f K.vac) c

theorem source_bounds {f:S→ℂ} (a:Integrable f mom) (m:MemLp f 2 mom) (w:X):
    Integrable (Z.sourceAmp f w) mom ∧ MemLp (Z.sourceAmp f w) 2 mom ∧
      size mom (Z.sourceAmp f w)≤‖w‖*size mom f:=
  B.bounded_actual (Z.relative 1) Z.photon_nn Z.photon_m a m w

theorem mask_move {f:S→ℂ} (a:Integrable f mom) (m:MemLp f 2 mom) (w:X) (b:Mask Λ) (c:S):
    B.act b (back (Z.sourceAmp f w) c)=back (Z.sourceAmp f (B.act b w)) c:=by
  rw [back,back,←(B.act b).integral_comp_comm (osc_mem (Z.source_bounds a m w).1 c)]
  apply integral_congr_ae;filter_upwards with p
  rw [map_smul,sourceAmp,sourceAmp,map_smul,B.commute]

theorem source_test [SecondCountableTopology (Lp ℂ 2 μ)] {f:S→ℂ}
    (a:Integrable f mom) (m:MemLp f 2 mom) (p:ℕ):Test B (Z.relative p) (Z.classical f):=by
  have h:=Z.source_bounds a m K.vac
  obtain ⟨L,l,r⟩:=Z.vacuum_fast p
  refine ⟨(back_vector h.1 h.2.1).1,?_,L*size mom f,mul_nonneg l (size_nn ..),?_⟩
  · intro c
    rw [classical,Chart.cut,Z.mask_move a m,show B.act (B.sector 0) K.vac=K.vac from K.bare]
  intro n
  simp only [classical,Z.mask_move a m]
  have k:=Z.source_bounds a m (B.act ((Z.relative p).piece n) K.vac)
  have e:=(back_vector k.1 k.2.1).2
  rw [size,e,mul_right_comm L]
  exact k.2.2.trans (mul_le_mul_of_nonneg_right (r n) (size_nn ..))


end Local
end UV.Conversion

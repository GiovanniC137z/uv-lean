import UV.MagneticConversionVariation
import UV.MagneticConversionSpectrum

/-! Interacting spectral statement at each fixed nonnegative strength. Current norm and spectral localization refer to the same positive square that mixes the two channels. -/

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
variable [SecondCountableTopology (Lp ℂ 2 μ)]

def ExactCurrent (κ:ℝ) (b:VectorPacket):Prop:=
  ∃ J:X, J≠0 ∧ 0<((M.square κ).energy J).real univ ∧
    (∀ v∈K.D,HasDerivAt (M.element κ (magnetic M.Z.L b) v) ⟪J,v⟫ 0 ∧
      HasDerivAt (deriv (M.element κ (magnetic M.Z.L b) v))
        (2*M.contact κ (magnetic M.Z.L b) v) 0) ∧
    ∀ {t:ℝ},0≤t→∀ w:X,F.Outside w t→(M.square κ).energy w (Iio t)=0

theorem nonzero_current {κ:ℝ} (p:0<κ) (b:VectorPacket) (a:∀ i,Packet (b i))
    (h:∃ i k,magnetic M.Z.L b i k≠0):M.ExactCurrent κ b:=by
  have t:=curl_packet M.Z.L a
  obtain ⟨J,j,g⟩:=M.current_exists t p h
  refine ⟨J,j,(M.square κ).energy_strict j,fun v e=>?_,fun {_} r _ e=>(M.square κ).lower r e⟩
  rw [g _ e]
  exact M.variations t κ e

def Spectral (κ:ℝ):Prop:=
  (M.square κ).SelfAdjoint ∧ ‖K.vac‖=1 ∧ (M.square κ).H K.vac 0 ∧
  (∀ c,F.U c K.vac=K.vac) ∧
  (∀ c v,(M.square κ).R (F.U c v)=F.U c ((M.square κ).R v)) ∧
  (∀ q∈(M.square κ).joint,‖q.2‖≤q.1) ∧
  (∀ v∈K.D,∀ w:Triple μ,(v,w)∈(M.square κ).graph→
      ‖w‖^2=κ*∑ i,∫ c:S,‖M.amplitudes i v c‖^2) ∧
  (0<κ→(∀ b:VectorPacket,(∀ i,Packet (b i))→(∃ i k,magnetic M.Z.L b i k≠0)→M.ExactCurrent κ b) ∧
    ∃ b:VectorPacket,(∀ i,Packet (b i)) ∧ reality b ∧ transverse b ∧ M.ExactCurrent κ b)

theorem exact_spectrum {κ:ℝ} (p:0≤κ):M.Spectral κ:=by
  have h:=M.matter.exact_vacuum M.light κ
  refine ⟨(M.square κ).hamiltonian,K.unit,h.1,h.2,(M.square κ).commute,
    fun _ a=>(M.square κ).joint_cone a,fun _ a _ r=>M.matter.bare_square M.light κ p a r,fun q=>
    ⟨M.nonzero_current q,probe,probe_packet,probe_real,probe_transverse,
      M.nonzero_current q probe probe_packet (detected M.Z.length)⟩⟩


end Model
end UV.Conversion

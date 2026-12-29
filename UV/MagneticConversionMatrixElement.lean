import UV.MagneticConversionTriplet
import UV.MagneticConversionCorrelate

/-! Evaluate the current against an actual vacuum pair. Orthogonality in spin and positive projected overlap eliminate cancellation with the photon sector. -/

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


theorem isolated {f:S→ℂ} {v:X} {i:Fin 3} (m:v∈K.D) (h:M.Pure v f i)
    (j:Fin 3) (c:S):
    M.matter.together M.light j (F.U c v)=
      (if j=i then back (M.Z.pairAmp f) c else 0):=by
  have y:M.light.value j (F.U c v)=0:=by
    change (lightRule M.Z.length M.pol j).readout B (M.Z.relative 1) (M.Y.atSlot (F.U c v))=_
    rw [M.Y.shift _ m]
    simp [Channel.readout,Channel.raw,Channel.slide,h.2]
  have d:Integrable (M.incident v j c) (mom.prod relativeMeasure):=
    (pairRule M.Z.length j).raw_mem B (M.Z.relative 2) (M.matter.ok j _ (K.stable _ m c))
  rw [ChannelSet.together,y,add_zero]
  change (∫ x,M.incident v j c x ∂mom.prod relativeMeasure)=_
  rw [integral_prod _ d]
  have r:(∫ k,∫ x,M.incident v j c (k,x) ∂relativeMeasure ∂mom)=
      ∫ k,∫ l,∫ s,M.incident v j c (k,l,s) ∂Measure.count ∂mom ∂mom:=by
    apply integral_congr_ae
    filter_upwards [d.prod_right_ae] with k e
    exact integral_prod _ e
  rw [r];simp_rw [M.combine m h]
  by_cases r:j=i
  · simp only [r,↓reduceIte,integral_smul,back,Local.pairAmp,Local.average]
  · simp [r]

variable [SecondCountableTopology (Lp ℂ 2 μ)]

theorem positive_current {f:Fin 3→S→ℂ} (a:∀ i,Packet (f i)) {κ:ℝ} (p:0<κ)
    (h:∃ i k,f i k≠0) {J:X}
    (m:∀ v∈K.D,⟪J,v⟫=M.matter.Response M.light (M.external f) κ v):
    J≠0:=by
  obtain ⟨i,q⟩:=h
  obtain ⟨v,b,e⟩:=M.make (a i) i
  have d:=m v b
  rw [ChannelSet.Response,Finset.sum_eq_single i] at d
  · have t:=M.Z.signal (a i) q
    simp only [M.isolated b e,↓reduceIte,external] at d
    intro r
    rw [r,inner_zero_left] at d
    have z:=(mul_eq_zero.mp d.symm).resolve_left (Complex.ofReal_ne_zero.mpr p.ne')
    rw [z,Complex.zero_re] at t
    exact (lt_irrefl _) t
  · intro j _ ne
    simp [M.isolated b e,ne,pair]
  simp

theorem current_exists {f:Fin 3→S→ℂ} (a:∀ i,Packet (f i)) {κ:ℝ} (p:0<κ)
    (h:∃ i k,f i k≠0):
    ∃ J:X,J≠0 ∧ ∀ v∈K.D,⟪J,v⟫=M.matter.Response M.light (M.external f) κ v:=by
  obtain ⟨J,g⟩:=M.source f a κ
  exact ⟨J,M.positive_current a p h g,g⟩


end Model
end UV.Conversion

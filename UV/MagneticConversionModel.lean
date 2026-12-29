import UV.MagneticConversionClassical
import UV.MagneticConversionLight

/-! Free Fock data in total and relative momentum coordinates. The single-pair sector contains packets with independent displacements, and the positive-frequency Maxwell row annihilates these states. These are free-coordinate identities, preceding any width measurement. -/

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

def Packet (f:S→ℂ):Prop:=Continuous f ∧ HasCompactSupport f

structure Model (K:Core F B) where
  Z:Local K
  pol:Polarization
  P:Removal K .pair relativeMeasure
  Y:Removal K .light helicityMeasure
  pair_packet:∀ v∈K.D,MemLp (P.atSlot v) 2 (mom.prod relativeMeasure) ∧
    ∃ r:ℝ,0≤r ∧ ∀ x,P.atSlot v x≠0→‖x.1-x.2.1‖≤r ∧ ‖x.2.1‖≤r
  photon_packet:∀ v∈K.D,MemLp (Y.atSlot v) 2 (mom.prod helicityMeasure) ∧
    ∃ r:ℝ,0≤r ∧ ∀ x,Y.atSlot v x≠0→‖x.1‖≤r
  create:∀ (s:Spin→ℂ) (f g:S→ℂ),Packet f→Packet g→∃ v∈K.D,
    (∀ x,P.atSlot v x=(s x.2.2*f x.1*g x.2.1) • K.vac) ∧ (∀ x,Y.atSlot v x=0)

namespace Model
variable (M:Model K)

def matter:ChannelSet K .pair relativeMeasure where
  row:=M.P
  rule:=pairRule M.Z.length
  ratio:=M.Z.relative 2
  ok:=by
    intro i v h
    obtain ⟨m,r,p,e⟩:=M.pair_packet v h
    refine ⟨m,M.Z.L^2*(r^2+r^2),by positivity,fun x hx=>?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (e x hx).1 2)
        (pow_le_pow_left₀ (norm_nonneg _) (e x hx).2 2)) (sq_nonneg _)

def light:ChannelSet K .light helicityMeasure where
  row:=M.Y
  rule:=lightRule M.Z.length M.pol
  ratio:=M.Z.relative 1
  ok:=by
    intro i v h
    obtain ⟨m,r,p,e⟩:=M.photon_packet v h
    exact ⟨m,M.Z.L*r,mul_nonneg M.Z.length.le p,
      fun x hx=>mul_le_mul_of_nonneg_left (e x hx) M.Z.length.le⟩

variable [SecondCountableTopology (Lp ℂ 2 μ)]

def square (κ:ℝ):Interaction F (Triple μ):=M.matter.interaction M.light κ

def external (f:Fin 3→S→ℂ):Fin 3→S→X:=fun i=>M.Z.classical (f i)

theorem source (f:Fin 3→S→ℂ) (h:∀ i,Packet (f i)) (κ:ℝ):
    ∃ J:X,∀ v∈K.D,⟪J,v⟫=M.matter.Response M.light (M.external f) κ v:=by
  apply M.matter.action
  · exact fun i=>M.Z.source_test ((h i).1.integrable_of_hasCompactSupport (h i).2)
      ((h i).1.memLp_of_hasCompactSupport (h i).2) 2
  exact fun i=>M.Z.source_test ((h i).1.integrable_of_hasCompactSupport (h i).2)
    ((h i).1.memLp_of_hasCompactSupport (h i).2) 1

end Model
end UV.Conversion

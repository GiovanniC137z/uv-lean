import UV.OpticalEndpointOrderedL2
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Realification of the momentum-space Maxwell current with a countable basis. Two quadratures preserve the real part of the complex pairing. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder
abbrev Signal := (Bool × Fin 4) × Photon
abbrev spectrumLaw : Measure Signal := Measure.count.prod photonLaw
abbrev NoiseSpace := Lp ℝ 2 spectrumLaw

def channel : Fin 4→Option (Fin 3) := Fin.cases none some
def splitReal (b:Bool) (u:ℂ) := if b then u.re else u.im

theorem splitReal_norm (b:Bool) (u:ℂ) : ‖splitReal b u‖≤‖u‖ := by
  rw [Real.norm_eq_abs]
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

theorem splitReal_dot (u v:ℂ) :
    (∑ b:Bool,splitReal b u*splitReal b v)=(u*conj v).re := by
  simp [splitReal,Complex.mul_re]

def waveUnit := (√(2*π*M.period 0*M.period 1*M.period 2))⁻¹

open scoped Classical in
def sampleMode (p:M.Path) (a:Address) (n:LiftIndex) (q:Signal) : ℝ :=
  if M.inside p then M.waveUnit*splitReal q.1.1 (M.sourceWave p a n q.2 (channel q.1.2))
  else 0

variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {a:Ω→Address} {n:Ω→LiftIndex}
theorem sample_m (hp:Measurable p) (ha:Measurable a) (hn:Measurable n) {q:Ω→Signal}
    (hq:Measurable q) : Measurable (fun v=>M.sampleMode (p v) (a v) (n v) (q v)) := by
  have h:Measurable (fun v:(Bool × Fin 4) × Ω=>
      splitReal v.1.1 (M.sourceWave (p v.2) (a v.2) (n v.2) (q v.2).2 (channel v.1.2))) := by
    apply measurable_from_prod_countable_right
    rintro ⟨b,i⟩
    have m:=M.source_m hp ha hn hq.snd (channel i)
    cases b
    · exact Complex.measurable_im.comp m
    · exact Complex.measurable_re.comp m
  exact Measurable.ite (M.inside_m.preimage hp) (measurable_const.mul
    (h.comp (f:=fun v:Ω=>((q v).1,v)) (hq.fst.prodMk measurable_id))) measurable_const

theorem sample_neg (p:M.Path) (t:ℝ) (x y:Spatial) (n:LiftIndex) (q:Signal) :
    M.sampleMode p (t,y,x) (-n) q= -M.sampleMode p (t,x,y) n q := by
  simp only [sampleMode,M.source_reverse]
  split
  · cases h:q.1.1 <;> simp [splitReal]
  · exact (neg_zero (G:=ℝ)).symm

end Model

end UV.OpticalMoment

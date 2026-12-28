import UV.OpticalEndpointHalves
import UV.OpticalEndpointPacket

/-! Composition over the common trajectory and the same independent photon variables. A charged boundary chain carries a spatial sum, while only closed lines introduce a Fourier carrier. -/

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

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Diagram (l r : List (Fin n)) (ν : Measure Y) (F : M.Base X n × Y→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : M.Path,M.inside p→∀ x : X,
    Chart beamLaw (M.pay M.lineCost p) l r (M.pay P p) ν (fun z y=>F ((p,x,z),y))

theorem identity_line (X : Type) [MeasurableSpace X] (n : ℕ) :
    M.Diagram ([] : List (Fin n)) [] (Measure.dirac ()) (fun _ : M.Base X n × Unit=>1) := by
  refine ⟨measurable_const,Power.unit,?_⟩
  intro p _ _
  rw [pay_one]
  refine ⟨measurable_const,?_⟩
  exact ((empty_word beamLaw (M.pay M.lineCost p) n).2).mono
    (by simp only [enorm_one,lintegral_const]; exact measurable_const)
    (fun _=>by simp) le_rfl

theorem combine {F : M.Base X n × Y→ℂ} {A : M.Base X n × Z→ℂ}
    (h : M.Diagram l r ν F) (g : M.Diagram j k ρ A) :
    M.Diagram (l++j) (r++k) (ν.prod ρ)
      (fun q : M.Base X n × Y × Z=>F (q.1,q.2.1)*A (q.1,q.2.2)) := by
  obtain ⟨m,P,b⟩:=h
  obtain ⟨e,Q,c⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (e.comp (measurable_fst.prodMk measurable_snd.snd)),P.times Q,?_⟩
  intro p hp x
  rw [pay_times]
  exact (b p hp x).join (c p hp x)

theorem opened {F : M.Point X Y n→ℂ} (h : M.Block true l r ν F) :
    M.Diagram l r (ν.prod Measure.count) F := by
  obtain ⟨m,P,b⟩:=h
  refine ⟨m,P,?_⟩
  intro p hp x
  obtain ⟨W,w,a⟩:=b p hp x
  exact open_word w
    (m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)) a

variable {Ω : Type} [MeasurableSpace Ω]

theorem Fourier_m {f : Ω→ℝ→ℂ} {ξ : Ω→ℝ} (m : Measurable (Function.uncurry f))
    (h : Measurable ξ) :
    Measurable (fun q=>intervalAmplitude 0 M.T (f q) (ξ q)) := by
  unfold intervalAmplitude
  apply Flow.moving_integral measurable_const measurable_const
  exact m.mul (wave_m (h.comp measurable_fst) measurable_snd)

theorem port_m {f g : Ω→ℝ→ℂ} {ξ : Ω→ℝ} (a : Measurable (Function.uncurry f))
    (b : Measurable (Function.uncurry g)) (c : Measurable ξ) :
    Measurable (fun q=>port M.T (f q) (g q) (ξ q)) :=
  ((M.Fourier_m a c.neg).mul (M.Fourier_m b c)).div_const _

end Model

end UV.OpticalMoment

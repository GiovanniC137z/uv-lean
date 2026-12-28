import UV.OpticalEndpointShiftGraph
import UV.OpticalEndpointShiftFourier

/-! Arbitrary products of marked traces, open lines, Fourier tests and common bounded multipliers. The incidence data carry both photon orientations. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {X Y Z:Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {n a b d:ℕ} {l r j k:List (Fin n)} {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ]

theorem staged_base {D:M.Base X n × Y→ℂ} (h:M.Bare X n l r ν D) :
    M.Staged l r ν D (fun _=>Ports.empty) := by
  have b:=M.bare_rule h
  refine ⟨b.1,Ports.empty_regular,fun _ _=>Ports.empty_valid,?_⟩
  simpa only [Ports.empty_price,Complex.ofReal_one,mul_one] using b

theorem staged_factor {D:M.Base X n × Y→ℂ} {P:M.Base X n × Y→Ports d}
    (h:M.Staged l r ν D P) (H:M.Mask (fun q:M.Base X n × Y=>q.1.1)) :
    M.Staged l r ν (fun q=>H.value q*D q) P := by
  refine ⟨H.m.mul h.1,h.2.1,h.2.2.1,?_⟩
  simpa only [mul_assoc] using M.wide_factor h.2.2.2 H

theorem staged_pair {D:M.Base X n × Y→ℂ} {P:M.Base X n × Y→Ports a}
    {E:M.Base X n × Z→ℂ} {Q:M.Base X n × Z→Ports b}
    (h:M.Staged l r ν D P) (g:M.Staged j k ρ E Q) :
    M.Staged (l++j) (r++k) (ν.prod ρ)
      (fun q:M.Base X n × Y × Z=>D (q.1,q.2.1)*E (q.1,q.2.2))
      (fun q=>(P (q.1,q.2.1)).add (Q (q.1,q.2.2))) := by
  let f:=fun q:M.Base X n × Y × Z=>(q.1,q.2.1)
  let z:=fun q:M.Base X n × Y × Z=>(q.1,q.2.2)
  have m:Measurable f:=measurable_fst.prodMk measurable_snd.fst
  have u:Measurable z:=measurable_fst.prodMk measurable_snd.snd
  refine ⟨(h.1.comp m).mul (g.1.comp u),(h.2.1.comp m).add (g.2.1.comp u),
    fun q hq=>(h.2.2.1 (f q) hq).add (g.2.2.1 (z q) hq),?_⟩
  have p:=M.wide_product h.2.2.2 g.2.2.2
  convert p using 1
  funext q
  simp only [Ports.add_price,Complex.ofReal_mul]
  ring

end Model

end UV.OpticalMoment

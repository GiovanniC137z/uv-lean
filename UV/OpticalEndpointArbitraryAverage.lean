import UV.OpticalEndpointArbitraryEnvelope
import UV.OpticalEndpointOrderedCharged

/-! The full vacuum in a real field at every charge, before any power-series expansion. Both Maxwell quadratures act on the same radial history. -/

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


variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)

open Hopping UV.SlabPhoton
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

theorem arbitrary_average {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F:M.Path × Ω→Flux) (h:flux_m F) (e:ℝ) :
    let ρ:=(f.charged M.ht).prod μ
    let Z:=fun x:M.Path × Ω=>M.movingDet b x.1 (F x) e
    Integrable Z ρ ∧ 0<∫ x,Z x ∂ρ := by
  intro ρ Z
  obtain ⟨C,_,u⟩:=M.complete_envelope b
  have i:Integrable Z ρ:=by
    apply ((M.charge_exp f C).comp_fst μ).mono'
      (M.movingDet_meas b measurable_fst h measurable_const).aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=μ)).ae (M.charged_wall f)] with x c
    exact u x.1 c (F x) e
  have z:∀ᵐ x ∂ρ,0<Z x:=ae_of_all _ fun _=>M.movingDet_pos b _ _ _
  refine ⟨i,(integral_pos_iff_support_of_nonneg_ae (z.mono fun _ a=>a.le) i).mpr ?_⟩
  have v:Function.support Z=ᵐ[ρ] (univ:Set (M.Path × Ω)):=by
    filter_upwards [z] with x c
    exact propext (iff_of_true c.ne' (mem_univ x))
  rw [measure_congr v,measure_univ]
  exact zero_lt_one

theorem full_maxwell {J:Type} [Countable J] (d:HilbertBasis J ℝ NoiseSpace) (e:ℝ) :
    let Z:=fun x:M.Path × (J→ℝ)=>M.movingDet b x.1 (M.gauge d x) e
    Integrable Z ((f.charged M.ht).prod (white J)) ∧ 0<∫ x,Z x ∂(f.charged M.ht).prod (white J) :=
  M.arbitrary_average b f (white J) (M.gauge d) (M.gauge_m d) e

end Model

end UV.OpticalMoment

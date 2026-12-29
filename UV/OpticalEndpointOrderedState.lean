import UV.OpticalEndpointOrderedReference
import UV.OpticalEndpointOrderedPrimitive

/-! Path integrations shared by the charged ground state and the optical neutral preparation. The radial exponential and polynomial bills refer to the entire path, with no independent sampling at successive visits. -/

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


structure SlabState where
  ρ:Measure M.Path
  [finite:IsFiniteMeasure ρ]
  live:0<ρ univ
  wall:∀ᵐ p ∂ρ,M.inside p
  paid:∀ (P:Power) (A:ℝ),(∫⁻ p,ENNReal.ofReal (exp (A*M.B p))*M.pay P p ∂ρ)<⊤
attribute [instance] SlabState.finite

variable (R:M.SlabState)
theorem valid_partition (small:2*|M.g|<M.m) {Ω:Type} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (F:M.Path × Ω→Flux) (h:flux_m F) (e:ℝ) :
    let ρ:=R.ρ.prod μ
    let Z:=fun x:M.Path × Ω=>M.realPartition x.1 (F x) e
    Integrable Z ρ ∧ 0<∫ x,Z x ∂ρ := by
  intro ρ Z
  obtain ⟨C,_,b⟩:=M.partition_b small
  have j:(∫⁻ p,ENNReal.ofReal (exp (C*M.B p)) ∂R.ρ)<⊤:=by
    simpa only [M.pay_one,mul_one] using R.paid Power.unit C
  have i:Integrable Z ρ:=by
    refine ⟨(M.partition_m small measurable_fst h measurable_const).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_prod_le _).trans_lt (lt_of_le_of_lt (lintegral_mono fun p=>?_) j)
    conv_rhs => rw [←mul_one (ENNReal.ofReal _),←measure_univ (μ:=μ),←lintegral_const]
    exact lintegral_mono (fun ξ=>ENNReal.ofReal_le_ofReal (b p (F (p,ξ)) e))
  have z:∀ᵐ x ∂ρ,0<Z x:=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=μ)).ae R.wall] with x c
    exact M.partition_pos _ c _ _
  refine ⟨i,(integral_pos_iff_support_of_nonneg_ae (z.mono fun _ a=>a.le) i).mpr ?_⟩
  have u:Function.support Z=ᵐ[ρ] (Set.univ:Set (M.Path × Ω)):=by
    filter_upwards [z] with x b
    exact propext (iff_of_true b.ne' (mem_univ x))
  rw [measure_congr u,show ρ=R.ρ.prod μ from rfl,←univ_prod_univ,Measure.prod_prod,measure_univ (μ:=μ),mul_one]
  exact R.live

open UV.SlabPhoton

theorem maxwell_average (small:2*|M.g|<M.m) {I:Type} [Countable I]
    (b:HilbertBasis I ℝ NoiseSpace) (e:ℝ) :
    let Z:=fun x:M.Path × (I→ℝ)=>M.realPartition x.1 (M.gauge b x) e
    Integrable Z (R.ρ.prod (white I)) ∧ 0<∫ x,Z x ∂R.ρ.prod (white I) :=
  M.valid_partition R small (white I) (M.gauge b) (M.gauge_m b) e

end Model

end UV.OpticalMoment

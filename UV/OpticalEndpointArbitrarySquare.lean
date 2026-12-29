import UV.OpticalEndpointArbitraryCost
import UV.OpticalEndpointArbitraryRates

/-! A time-directed Hilbert–Schmidt bound using only the squared spatial rows integrated over the source time. -/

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


open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

theorem edge_square {D:ℝ} (p:M.Path) (h:∀ t∈Ioc 0 M.T,∀ y:X,
    (∫ x,‖K.hop t y x‖^2 ∂μ)≤D*M.demand p t) (i:Bool) :
    squareCost (M.spaceTime μ) (M.fullEdge K.toEntry i) ≤
      (M.slab.real univ*μ.real univ*D)*M.B p := by
  let F:=M.fullEdge K.toEntry i
  let ρ:=M.spaceTime μ
  have q:Integrable (fun z:(ℝ × X) × (ℝ × X)=>‖F.val z.1 z.2‖^2) (ρ.prod ρ):=by
    apply Integrable.of_bound (F.measurable.norm.pow_const 2).aestronglyMeasurable (F.bound^2)
    exact ae_of_all _ fun z=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (F.bounded _ _) 2
  have a (v:ℝ × X) : Integrable (fun x:X=>‖K.hop v.1 v.2 x‖^2) μ:=by
    have m:Measurable (fun x:X=>K.hop v.1 v.2 x):=
      K.m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    apply Integrable.of_bound (m.norm.pow_const 2).aestronglyMeasurable (K.C^2)
    exact ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.b _ _ _) 2
  have j:Integrable (fun v:ℝ × X=>M.slab.real univ*D*M.demand p v.1) ρ :=
    ((M.demand_int p).comp_fst μ).const_mul _
  rw [squareCost,integral_prod_symm _ q]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _=>integral_nonneg fun _=>sq_nonneg _) j ?_).trans_eq ?_
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=μ)).ae
      (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=M.T)))] with v hv
    calc
      _≤∫ z:ℝ × X,‖K.hop v.1 v.2 z.2‖^2 ∂ρ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) ((a v).comp_snd M.slab)
        refine ae_of_all _ fun z=>?_
        apply pow_le_pow_left₀ (norm_nonneg _)
        change ‖M.directSlot i z.1 v.1*K.hop v.1 z.2 v.2‖≤_
        rw [norm_mul,K.adj _ v.2 z.2,Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (M.slot_one ..)
      _≤_:=by
        rw [integral_fun_snd (fun x:X=>‖K.hop v.1 v.2 x‖^2),smul_eq_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (h v.1 hv _) measureReal_nonneg
  · rw [integral_const_mul,integral_fun_fst (M.demand p),smul_eq_mul]
    have e:(∫ t,M.demand p t ∂M.slab)=M.B p := by
      rw [B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le];rfl
    rw [e];ring

end Model

end UV.OpticalMoment

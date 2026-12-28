import UV.OpticalEndpointInteriorPhysicalEnds

/-! The entire sum of absolute ordered graphs costs the product of the two weighted endpoint norms, for any signed or complex test and also at zero. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder Hopping

def neutralAbsolute (v w : RadialEnd) (q:M.TimeSample) :=
  ∫⁻ p,M.timeSlots.lengthSum q.d (fun z=>∫⁻ x,∫⁻ y,‖(M.timeSlots.timeBill z:ℂ)*
    M.integrand (fun _=>(M.positiveCycles p:ℂ)) q.F (p,(z,x),y)‖ₑ
      ∂carriers q.n q.ν ∂q.μ) ∂M.neutralSlab (scaledEnd v) (scaledEnd w)

theorem neutral_absolute (small:2*|M.g|<M.m) (q:M.TimeSample) :
    ∃ D : ℝ, 0≤D ∧ ∀ v w : RadialEnd, M.neutralAbsolute v w q ≤
      ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  letI:=M.timeSlots.strings_finite small
  let μ:=(tuples M.timeSlots.strings q.d).prod q.μ
  have h:=M.graph_rule q.incidence
  obtain ⟨P,b⟩:=M.charged_cost h q.pairL q.pairR
  obtain ⟨C,_,w⟩:=M.positiveLog_bound small
  obtain ⟨D,hd,a⟩:=M.neutral_price P C
  refine ⟨D*(μ univ).toReal,mul_nonneg hd ENNReal.toReal_nonneg,fun v₁ v₂=>?_⟩
  have j:=mul_le_mul_right' (a (scaledEnd v₁) (scaledEnd v₂)) (μ univ)
  rw [←lintegral_mul_const' _ _ (measure_ne_top μ univ),scaled_end_norm,scaled_end_norm] at j
  refine le_trans (lintegral_mono_ae ?_) (j.trans_eq ?_)
  · filter_upwards [(show ∀ᵐ p ∂M.neutralSlab (scaledEnd v₁) (scaledEnd v₂),M.inside p from
      (withDensity_absolutelyContinuous ..).ae_le M.good)] with p hp
    let V:=fun _:M.Path × ((Fin q.d→Tape) × q.aux)=>(M.positiveCycles p:ℂ)
    have m:=M.integrand_m (A:=V) measurable_const h.1
    rw [←M.timeSlots.absolute_stretches small (μ:=q.μ) (ν:=carriers q.n q.ν)
      (F:=fun u=>M.integrand V q.F (p,u)) (m.comp (measurable_prodMk_left (x:=p)))]
    refine (lintegral_prod_le _).trans ?_
    rw [←lintegral_const]
    apply lintegral_mono
    intro x
    refine (b V p hp x).trans (mul_le_mul' ?_ le_rfl)
    have u:0≤M.positiveCycles p:=by
      rw [positiveCycles,(M.cycles_exp p).tsum_eq];exact exp_nonneg _
    rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg u]
    exact ENNReal.ofReal_le_ofReal (w p hp).2
  · rw [show ‖v₁‖*(D*(μ univ).toReal*‖v₂‖)=‖v₁‖*(D*‖v₂‖)*(μ univ).toReal by ring,
      ENNReal.ofReal_mul (show 0≤‖v₁‖*(D*‖v₂‖) by positivity),ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Model

end UV.OpticalMoment

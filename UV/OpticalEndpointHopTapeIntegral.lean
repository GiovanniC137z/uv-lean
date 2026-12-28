import UV.OpticalEndpointHopMasks

/-! Unfold any finite product of stretches under the absolute integral. Each independent length and each internal time is kept with its original unweighted measure. -/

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
open Hopping
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν] {d:ℕ}

theorem absolute_stretches (small:2*|M.g|<M.m)
    {F:((Fin d→Tape) × X) × Y→ℂ} (m:Measurable F) :
    (∫⁻ u,‖F u‖ₑ ∂((tuples M.strings d).prod μ).prod ν)=
    M.lengthSum d (fun z=>∫⁻ x,∫⁻ y,‖(M.timeBill z:ℂ)*F ((z,x),y)‖ₑ ∂ν ∂μ) := by
  letI:=M.strings_finite small
  rw [lintegral_prod _ m.enorm.aemeasurable,lintegral_prod _ m.enorm.lintegral_prod_right'.aemeasurable]
  have a:Measurable (fun u:(Fin d→Tape) × X=>∫⁻ y,‖F (u,y)‖ₑ ∂ν) :=
    m.enorm.lintegral_prod_right'
  rw [M.all_lengths small (f:=fun z=>∫⁻ x,∫⁻ y,‖F ((z,x),y)‖ₑ ∂ν ∂μ)
    a.lintegral_prod_right']
  congr 1
  funext z
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [enorm_mul,←ofReal_norm (M.timeBill z:ℂ),Complex.norm_real,Real.norm_of_nonneg (M.bill_nn z)]

theorem bill_port {c:ℝ} (a b:ℝ→ℂ) (ξ:ℝ) :
    port M.T (fun t=>(c:ℂ)*a t) b ξ=(c:ℂ)*port M.T a b ξ ∧
    port M.T a (fun t=>(c:ℂ)*b t) ξ=(c:ℂ)*port M.T a b ξ := by
  simp only [port,intervalAmplitude,mul_assoc (c:ℂ),intervalIntegral.integral_const_mul]
  constructor <;> ring

end Model

end UV.OpticalMoment

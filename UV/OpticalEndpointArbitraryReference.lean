import UV.OpticalEndpointArbitraryAverage
import UV.OpticalEndpointOrderedGround

/-! The integrated constant coefficient and the normalized reference use the same full onsite determinant. -/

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


variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState)

def referenceDet (p:M.Path) := M.movingDet b p noField 0

def fullVacuum : Term where
  base:=M.Path
  μ:=R.ρ
  val p:=(M.referenceDet b p:ℂ)

theorem ref_integrable : Integrable (M.referenceDet b) R.ρ := by
  obtain ⟨C,_,u⟩:=M.complete_envelope b
  have j:(∫⁻ p,ENNReal.ofReal (exp (C*M.B p)) ∂R.ρ)<⊤:=by
    simpa only [M.pay_one,mul_one] using R.paid Power.unit C
  refine ⟨(M.movingDet_meas b measurable_id (constant_flux noField)
    measurable_const).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact lt_of_le_of_lt (lintegral_mono_ae (R.wall.mono fun p hp=>
    ENNReal.ofReal_le_ofReal (u p hp noField 0))) j

theorem full_positive :
    (M.fullVacuum b R).good ∧ 0<(M.fullVacuum b R).value.re ∧
      (M.fullVacuum b R).value.im=0 := by
  have z:=M.ref_integrable b R
  refine ⟨z.ofReal,?_⟩
  have a:(M.fullVacuum b R).value=((∫ p,M.referenceDet b p ∂R.ρ:ℝ):ℂ) :=
    integral_complex_ofReal
  rw [a,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨(integral_pos_iff_support_of_nonneg (fun p=>(M.movingDet_pos b p noField 0).le)
    z).mpr ?_,rfl⟩
  have w:Function.support (M.referenceDet b)=univ :=
    Set.eq_univ_of_forall (fun p=>(M.movingDet_pos b p noField 0).ne')
  change 0<R.ρ (Function.support (M.referenceDet b))
  rw [w];exact R.live

omit [Countable I] in
theorem zero_charge_average {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (A:M.Path × Ω→Flux) :
    (∫ z:M.Path × Ω,(M.movingDet b z.1 (A z) 0:ℂ) ∂R.ρ.prod μ)=(M.fullVacuum b R).value := by
  simp_rw [M.movingDet_initial b]
  rw [integral_fun_fst (fun p:M.Path=>(M.movingDet b p noField 0:ℂ)),
    show μ.real univ=1 by simp [Measure.real],one_smul]
  rfl

end Model

end UV.OpticalMoment

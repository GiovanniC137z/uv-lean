import UV.NeutralTipCellCoulombForm
import UV.NeutralTipHeatIncrement

/-! The heat step pays for the full form energy of its output, including the inverse spectrum at zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamResummed.heat_diff UV.SeamResummed.slope_cont from UV.NeutralTipSlabVariation

abbrev Operator := RadialL2 →L[ℂ] RadialL2
def slope (t : ℝ) := dslope (inverseHeat t) 0
def generatorStep (t : ℝ) : Operator := cfc (slope t) complexNeutralGreen

theorem slope_continuous (t : ℝ) : Continuous (slope t) :=
  UV.SeamResummed.slope_cont (UV.SeamResummed.heat_diff t) 0

theorem step_identity (t x : ℝ) : x*slope t x=inverseHeat t x := by
  simpa only [sub_zero,inverseHeat,zero_div,expNegInvGlue.zero,smul_eq_mul,slope] using
    sub_smul_dslope (inverseHeat t) 0 x

def budget (t x : ℝ) :=
  inverseHeat t x*inverseHeat t x+2*t*(slope t x*inverseHeat t x)

theorem budget_one {t x : ℝ} (ht : 0<t) (hx : 0≤x) : ‖budget t x‖≤1 := by
  rcases hx.eq_or_lt with rfl|p
  · simp [budget,inverseHeat,expNegInvGlue.zero]
  let a := t/x
  have ha : 0<a := div_pos ht p
  have e : budget t x=(2*a+1)*exp (-(2*a)) := by
    have h : slope t x=inverseHeat t x/x := (eq_div_iff p.ne').mpr
      ((mul_comm ..).trans (step_identity _ _))
    rw [budget,h,inverseHeat_positive_energy p ht,neg_div,show -(2*a)= -a + -a by ring,exp_add]
    dsimp only [a]
    ring
  rw [e,Real.norm_of_nonneg (by positivity),exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  exact Real.add_one_le_exp _

def heatBudget (t : ℝ) : Operator :=
  neutralFriedrichsHeat t * neutralFriedrichsHeat t +
    (2*t) • (generatorStep t * neutralFriedrichsHeat t)

theorem budget_norm {t : ℝ} (ht : 0<t) : ‖heatBudget t‖≤1 := by
  let G := complexNeutralGreen
  let v := inverseHeat t
  let w := slope t
  have a : Continuous v := (UV.SeamResummed.heat_diff t).continuous
  have b : Continuous w := slope_continuous t
  have h : cfc (budget t) G=heatBudget t := by
    unfold budget
    rw [cfc_add G (fun x => v x*v x) (fun x => 2*t*(w x*v x)) (a.mul a).continuousOn
      (continuous_const.mul (b.mul a)).continuousOn,
      cfc_const_mul (2*t) (fun x => w x*v x) G (b.mul a).continuousOn,
      cfc_mul v v G a.continuousOn a.continuousOn,
      cfc_mul w v G b.continuousOn a.continuousOn]
    rfl
  rw [←h]
  apply norm_cfc_le zero_le_one
  intro x hx
  exact budget_one ht (spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx)

end UV.OpticalMoment

end

/-! Half-density energy coordinate for the exact killed neutral transfer in the quartic normal variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.heat_factor from UV.NeutralTipHeatKernel
def energyVec (t : ℝ) (f : RadialL2) : RadialL2 :=
  complexNeutralVolterra.adjoint (generatorStep t f)

theorem recover (t : ℝ) (f : RadialL2) :
    complexNeutralVolterra (energyVec t f)=neutralFriedrichsHeat t f := by
  rw [UV.OpticalPairVolume.heat_factor]
  rfl

theorem step_tip (t : ℝ) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,‖neutralFriedrichsHeat t f r‖≤2*sqrt r*‖energyVec t f‖ := by
  rw [←recover]
  exact complex_neutral_volterra_tip_bound _

theorem adjoint_pair (P : Operator) (hP : IsSelfAdjoint P) (f g : RadialL2) :
    ⟪f,P g⟫=⟪P f,g⟫ := by
  rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,hP.star_eq]

theorem scalar_energy (t : ℝ) (f : RadialL2) :
    ⟪f,generatorStep t (neutralFriedrichsHeat t f)⟫=⟪energyVec t f,energyVec t f⟫ := by
  have h : IsSelfAdjoint (generatorStep t) := cfc_predicate _ _
  rw [adjoint_pair _ h,←recover,←ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem energy_law {t : ℝ} (ht : 0<t) (f : RadialL2) :
    ‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 ≤ ‖f‖^2 := by
  have h : (⟪f,heatBudget t f⟫).re=‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 := by
    change (⟪f,neutralFriedrichsHeat t (neutralFriedrichsHeat t f)+
      ((2*t:ℝ):ℂ) • generatorStep t (neutralFriedrichsHeat t f)⟫).re=_
    rw [inner_add_right,inner_smul_right,scalar_energy,
      adjoint_pair _ (neutral_friedrichs_heat_selfAdjoint t),Complex.add_re,Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simp
  have b := (heatBudget t).le_of_opNorm_le (budget_norm ht) f
  rw [←h,sq]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (by simpa using b) (norm_nonneg _)))

end UV.OpticalMoment

end


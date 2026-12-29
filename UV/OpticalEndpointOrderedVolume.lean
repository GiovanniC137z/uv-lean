import UV.OpticalEndpointOrderedCell

/-! The reciprocal cell and its Fourier normalization for independent periods. -/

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


def cellSize := M.period 0*M.period 1*M.period 2
theorem cellSize_pos : 0<M.cellSize :=
  mul_pos (mul_pos (M.period_pos _) (M.period_pos _)) (M.period_pos _)
theorem cell_volume_eq : M.cellLaw.real univ=M.cellSize := by
  let box := univ.pi fun i=>Ico (0:ℝ) (M.period i)
  have mb : MeasurableSet box:=MeasurableSet.univ_pi fun _=>measurableSet_Ico
  have eq:M.cell=WithLp.ofLp ⁻¹' box:=by
    ext x
    simp only [cell,twoBandTorusCell,mem_setOf_eq,mem_preimage,box,Set.mem_pi,mem_univ,forall_const,
      Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    rfl
  rw [Measure.real,cellLaw,Measure.restrict_apply_univ,eq,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage mb.nullMeasurableSet]
  change (volume (univ.pi fun i=>Ico (0:ℝ) (M.period i))).toReal=_
  rw [Real.volume_pi_Ico]
  simp only [Fin.prod_univ_three,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (M.period_pos _).le,cellSize]

def siteLift : Site ≃ LiftIndex where
  toFun k:=(k 0,k 1,k 2)
  invFun n:=![n.1,n.2.1,n.2.2]
  left_inv k:=by ext i;fin_cases i <;> rfl
  right_inv n:=rfl
theorem lift_site (k:Site) : M.cover (siteLift k)=orderedTorusMomentum M.period k := by
  ext i
  fin_cases i <;> rfl

theorem density_factor {w:ℝ} (hw:0<w) :
    (∏ i,sqrt π/(w*M.δ i))=M.cellSize*((4*π*w^2)^(3/2:ℝ))⁻¹ := by
  have h: (4*π*w^2)^(3/2:ℝ)=(2*sqrt π*w)^3:=by
    rw [show (3/2:ℝ)=1/2*↑(3:ℕ) by norm_num,Real.rpow_mul (by positivity),←sqrt_eq_rpow,
      Real.rpow_natCast,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq hw.le]
    norm_num
  rw [h,Fin.prod_univ_three,cellSize,period,period,period]
  have a:=M.spacings 0
  have b:=M.spacings 1
  have c:=M.spacings 2
  have d:=sqrt_pos_of_pos pi_pos
  field_simp
  nlinarith [show (sqrt π)^6=π^3 by rw [show (6:ℕ)=2*3 by rfl,pow_mul,sq_sqrt pi_pos.le]]

end Model

end UV.OpticalMoment

import UV.OpticalEndpointOrderedUnfold
import UV.NeutralTipMaxwellPoisson

/-! Rectangular three-torus heat identity with the full complex phase. The periods can all be different. -/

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


open private UV.NeutralTipMaxwell.axisWave UV.NeutralTipMaxwell.axisWave_norm
  UV.NeutralTipMaxwell.axisImage_summable UV.NeutralTipMaxwell.product_tsum
  from UV.NeutralTipMaxwellPoisson
open UV.NeutralTipMaxwell

def allImageTerm (w:ℝ) (x:Spatial) (k:Site) :=
  exp (-(‖orderedTorusMomentum M.period k-x‖^2)/(4*w^2))

def modeGauss (w:ℝ) (k:Site) := exp (-(w^2*‖M.momentum k‖^2))
theorem theta_three {w:ℝ} (hw:0<w) (x:Spatial) :
    HasSum (fun k=>(M.modeGauss w k:ℂ)*M.placeWave k x)
      (((∏ i,sqrt π/(w*M.δ i))*(∑' k,M.allImageTerm w x k):ℝ):ℂ) := by
  let F := fun (i : Fin 3) => UV.NeutralTipMaxwell.axisWave (w*M.δ i) (M.δ i*x i)
  let G := fun (i : Fin 3) (n : ℤ) => exp (-(((2*π/M.δ i)*(n:ℝ)-x i)/(2*w))^2)
  have sF (i : Fin 3) : Summable (fun n => ‖F i n‖) := by
    simp only [F,UV.NeutralTipMaxwell.axisWave_norm]
    exact UV.ExtendNativeHolonomy.normalWinding_gaussian_summable (sq_pos_of_pos (mul_pos hw (M.spacings i)))
  have sG (i : Fin 3) : Summable (fun n => ‖G i n‖) := by
    simp only [G,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    have hd:=M.spacings i
    exact UV.NeutralTipMaxwell.axisImage_summable (by positivity) (by positivity) _
  have part (i : Fin 3) : (∑' n, F i n) = ((sqrt π/(w*M.δ i)*(∑' n, G i n)):ℝ) := by
    rw [show (∑' n, F i n)=_ from axis_heat_poisson (mul_pos hw (M.spacings i)) (M.δ i*x i)]
    congr 2
    apply tsum_congr; intro n
    have hd:=M.spacings i
    dsimp only [G]; congr 3; field_simp
  have coef (k : OrderedHopWinding) :
      (∏ i, F i (k i)) = ((exp (-(w^2*‖M.momentum k‖^2)):ℝ):ℂ)*
        Complex.exp (((inner ℝ (M.momentum k) x):ℂ)*Complex.I) := by
    simp only [F,UV.NeutralTipMaxwell.axisWave,Finset.prod_mul_distrib,←Complex.ofReal_prod,←Real.exp_sum,←Complex.exp_sum]
    congr 2
    · congr 1
      rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [momentum,orderedTorusMomentum,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow]; ring
    · simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      simp only [momentum,orderedTorusMomentum,PiLp.toLp_apply]; push_cast; ring
  have img (k : OrderedHopWinding) : (∏ i, G i (k i)) = M.allImageTerm w x k := by
    rw [allImageTerm,EuclideanSpace.norm_sq_eq]
    simp only [G,←Real.exp_sum,Finset.sum_div,←Finset.sum_neg_distrib,neg_div]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [orderedTorusMomentum,PiLp.sub_apply,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
    unfold period
    field_simp; ring
  have ps := UV.NeutralTipMaxwell.product_tsum F sF
  have pg := UV.NeutralTipMaxwell.product_tsum G sG
  have h:=ps.2
  simp_rw [part,←Complex.ofReal_prod,Finset.prod_mul_distrib,←pg.2,img] at h
  rw [←h]
  exact ps.1.hasSum.congr_fun (fun k=>(coef k).symm)

end Model

end UV.OpticalMoment

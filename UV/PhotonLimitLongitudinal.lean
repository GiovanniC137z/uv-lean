import UV.PhotonLimitExactForms
import UV.PhotonLimitPolar

/-! A spatial gradient is a true null vector of the Maxwell form. The same holds on the interacting probability space by the upper comparison. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


def grad (f:Profile):Tests:=fun i=>d i f
def fall (u:Spatial):Envelope where
  k t:=exp (-‖u‖*|t|)
  ct:=by fun_prop
  bound:=⟨1,fun t=>by
    rw [abs_of_pos (exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (abs_nonneg _))⟩

def quarter (f g:Profile) (u:Spatial):=∫ y:Event,
  -((fall u).offset y.1).listen u (-⟪u,y.2⟫+π/2) f*g y
theorem derivative_factor (f g:Profile) (i:Fin 3) (u:Spatial):
    cross (fall u).k u (d i f) g=u i*quarter f g u:=by
  rw [cross,Measure.volume_eq_prod Event Event,
    integral_prod_symm _ ((fall u).cross_int u (d i f) g),quarter,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Envelope.at_one,Envelope.first]
  ring

theorem grad_factor (f g:Profile) (i:Fin 3) (w u:Spatial):
    maxwell (axis i).val w (grad f i) g u=
    (u i*⟪trans u (axis i).val,trans u w⟫)*(Mesh.coeff*‖u‖⁻¹*quarter f g u):=by
  have h:cross (core u (axis i).val w) u (d i f) g=
      ⟪trans u (axis i).val,trans u w⟫*cross (fall u).k u (d i f) g:=by
    rw [cross,cross,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [integrand,fall,core,mul_assoc]
  rw [maxwell,raw,grad,h,derivative_factor]
  ring

theorem grad_sum (f g:Profile) (w u:Spatial):
    (∑ i,maxwell (axis i).val w (grad f i) g u)=0:=by
  simp only [grad_factor,←Finset.sum_mul]
  have h:(∑ i,u i*⟪trans u (axis i).val,trans u w⟫)=0:=by
    have e:trans u u=0:=by
      by_cases p:u=0
      · rw [p,map_zero]
      rw [trans_formula,real_inner_self_eq_norm_sq,div_self (by positivity),one_smul,sub_self]
    have t:⟪trans u u,trans u w⟫=0:=by rw [e,inner_zero_left]
    have l:⟪trans u (∑ i,u i • (axis i).val),trans u w⟫=0:=by rw [←expand_axis u];exact t
    simpa only [map_sum,map_smul,sum_inner,real_inner_smul_left] using l
  rw [h,zero_mul]

end Family
end Cell
end UV.PhotonLimit

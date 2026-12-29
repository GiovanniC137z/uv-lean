import UV.WilsonChargeTaylorBound
import UV.HeatLinkSpectralDeficit

/-! A finite Hadamard estimate sharpened by the measured column masses. The diagonal of every marked chiral hop vanishes, including after complex polynomial continuation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]
open Matrix UV.HeatLinkDeterminant
open scoped ComplexConjugate
variable [Fintype I]

open private UV.WilsonCharge.gram_det_bound UV.WilsonCharge.gram_trace from UV.WilsonChargeDetBound

theorem columns_one (B:Matrix I I ℂ) (h:∀ j,∑ i,‖B i j‖^2=1):‖B.det‖≤1:=by
  have g:=UV.WilsonCharge.gram_det_bound B
  rw [UV.WilsonCharge.gram_trace,squareSum,Finset.sum_comm] at g
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_self,exp_zero] at g
  nlinarith only [g,sq_nonneg (‖B.det‖-1)]

def cost (A:Matrix I I ℂ) (j:I):=∑ i,‖A i j‖^2
omit [DecidableEq I] in
theorem cost_nn (A:Matrix I I ℂ) (j:I):0≤cost A j:=Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem cost_add (A:Matrix I I ℂ) (d:∀ j,A j j=0) (j:I):
    cost (1+A) j=1+cost A j:=by
  have u (i:I):‖(1+A) i j‖^2=(if i=j then 1 else 0)+‖A i j‖^2:=by
    by_cases h:i=j
    · subst i;simp [d]
    simp [h]
  simp only [cost,u,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem gram_scale (A:Matrix I I ℂ) (d:∀ j,A j j=0):
    let D:=fun j=>(√(1+cost A j):ℂ)
    ‖((1+A)*Matrix.diagonal (fun j=>(D j)⁻¹)).det‖≤1:=by
  intro D
  apply columns_one
  intro j
  simp only [Matrix.mul_diagonal,norm_mul,norm_inv,mul_pow,←Finset.sum_mul]
  change cost (1+A) j*(‖D j‖⁻¹)^2=1
  have p:0<1+cost A j:=add_pos_of_pos_of_nonneg zero_lt_one (cost_nn ..)
  unfold D
  rw [cost_add A d,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),inv_pow,sq_sqrt p.le,
    mul_inv_cancel₀ p.ne']

theorem column_log (A:Matrix I I ℂ) (d:∀ j,A j j=0):
    ‖regularizedDet A‖≤exp ((∑ j,log (1+cost A j))/2):=by
  have g:=gram_scale A d
  have a (j:I):0<√(1+cost A j):=sqrt_pos_of_pos (by have:=cost_nn A j;positivity)
  have c (j:I):√(1+cost A j)=exp (log (1+cost A j)/2):=by
    exact Real.sqrt_eq_rpow _ |>.trans (by
      rw [Real.rpow_def_of_pos (by have:=cost_nn A j;positivity)]
      congr 1;ring)
  dsimp only at g
  rw [Matrix.det_mul,Matrix.det_diagonal,norm_mul,norm_prod] at g
  simp only [norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)] at g
  simp only [Finset.prod_inv_distrib,c,←Real.exp_sum,←Finset.sum_div] at g
  rw [←div_eq_mul_inv,div_le_one (exp_pos _)] at g
  have t:A.trace=0:=by simp [Matrix.trace,Matrix.diag,d]
  rwa [regularizedDet,t,neg_zero,Complex.exp_zero,mul_one]


end UV.CriticalWilson

import UV.CriticalWilsonColumns
import UV.WilsonChargeHSOperator

/-! Columnwise Hadamard bound in the unrestricted Hilbert–Schmidt limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]
open UV.HeatLinkDeterminant

open private UV.WilsonCharge.norm_sq_tsum from UV.WilsonChargeHSOperator

def mass (a:HSKernel I) (j:I) := ∑' i,‖matrixEntry a i j‖^2

omit [DecidableEq I] in
theorem col_sum (a:HSKernel I) (j:I) : Summable fun i=>‖matrixEntry a i j‖^2 :=
  (matrix_entry_square a).prod_symm.prod_factor j

omit [DecidableEq I] in
theorem mass_nn (a:HSKernel I) (j:I):0≤mass a j:=tsum_nonneg fun _=>sq_nonneg _

omit [DecidableEq I] in
theorem mass_total (a:HSKernel I) : HasSum (mass a) (‖a‖^2):=by
  let f:=fun p : I×I=> ‖a p‖^2
  have h:Summable (fun p:I×I=> f p.swap):=
    (Equiv.prodComm I I).summable_iff.mpr (matrix_entry_square a)
  apply h.prod.hasSum_iff.mpr
  rw [←h.tsum_prod,←UV.WilsonCharge.norm_sq_tsum]
  exact (Equiv.prodComm I I).tsum_eq f

def loss (a:HSKernel I) := ∑' j, deficit (mass a j)

omit [DecidableEq I] in
theorem gains (a:HSKernel I) :
    HasSum (fun j=>log (1+mass a j)) (‖a‖^2-loss a):=by
  have hd (i) := deficit_bounds (mass_nn a i)
  have hn (i) : 0≤deficit (mass a i) :=
    (div_nonneg (sq_nonneg _) (by have:=mass_nn a i;positivity)).trans (hd i).1
  have h:=(mass_total a).summable.of_nonneg_of_le hn (fun i => (hd i).2.1)
  exact ((mass_total a).sub h.hasSum).congr_fun (fun i=>by simp [deficit])

theorem full_log (a:HSKernel I) (diag:∀ j,matrixEntry a j j=0):
    ‖hsDet a‖≤exp ((‖a‖^2-loss a)/2):=by
  apply le_of_tendsto' (hs_det_limit a).norm
  intro s
  apply (column_log (hsSection s a) (fun j=>diag j)).trans
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h:=(gains a).summable.sum_le_tsum s (fun i _=>log_nonneg (by linarith [mass_nn a i]))
  rw [(gains a).tsum_eq,←Finset.sum_coe_sort s (fun j=>log (1+mass a j))] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro j _
  apply Real.log_le_log (by have:=cost_nn (hsSection s a) j;positivity)
  apply add_le_add le_rfl
  have p:=(col_sum a (j:I)).sum_le_tsum s (fun _ _=>sq_nonneg _)
  rw [←Finset.sum_coe_sort s (fun i=> ‖matrixEntry a i j‖^2)] at p
  exact p


end UV.CriticalWilson

import UV.CriticalWilsonLogModule
import UV.CriticalWilsonLogProject

/-! Pass the regularized determinant product law to unrestricted square-summable tables. The trace correction is essential. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


theorem cut_product (s : Finset I) (a b : HSKernel I) :
    hsSection s (times (op a) (clip s b)) = hsSection s a * hsSection s b := by
  ext i j
  change times (op a) (clip s b) (i,j) = _
  rw [← entry,times_op,← (product_entries a (clip s b) i j).tsum_eq,Matrix.mul_apply]
  rw [tsum_eq_sum (s:=s) (fun k hk => by rw [clip_entry]; simp [hk])]
  rw [←Finset.sum_coe_sort s (fun k => a (i,k) * clip s b (k,j))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [clip_entry,if_pos (Finset.mem_product.mpr ⟨k.property,j.property⟩)]
  rfl

variable [DecidableEq I]

theorem det_product (a b : HSKernel I) :
    hsDet a * hsDet b =
      hsDet (a+b+times (op a) b) * Complex.exp (tr a b) := by
  have h := ((times (op a)).continuous.tendsto b).comp (clip_tendsto b)
  have z := hs_det_joint (s:=id) tendsto_id (h.const_add (a+b))
  apply tendsto_nhds_unique ((hs_det_limit a).mul (hs_det_limit b))
  apply (z.mul (trace_limit a b).cexp).congr
  intro s
  change regularizedDet (hsSection s (a+b+times (op a) (clip s b))) * _ = _
  rw [regularized_det_product,←cut_product]
  rfl

theorem zero_det : hsDet (0 : HSKernel I) = 1 := by
  apply tendsto_nhds_unique (hs_det_limit 0)
  apply tendsto_const_nhds.congr
  intro s
  change (1:ℂ) = regularizedDet (0 : Matrix s s ℂ)
  simp [regularizedDet]


end UV.CriticalWilson.LogDeficit

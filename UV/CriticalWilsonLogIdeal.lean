import UV.CriticalWilsonLogColumns

/-! One bounded factor acts on the entire Hilbert–Schmidt space with its operator norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable (T : Op I) (a : HSKernel I)
open private norm_sq_tsum from UV.WilsonChargeHSOperator

theorem col_cost :
    Summable (fun j => ‖T (op a (modeBasis I j))‖^2) ∧
    (∑' j, ‖T (op a (modeBasis I j))‖^2) ≤ (‖T‖*‖a‖)^2 := by
  have b := (columns a).mul_left (‖T‖^2)
  have h (j : I) : ‖T (op a (modeBasis I j))‖^2 ≤ ‖T‖^2*‖op a (modeBasis I j)‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have s := b.summable.of_nonneg_of_le (fun _ => sq_nonneg _) h
  refine ⟨s,?_⟩
  rw [mul_pow,←b.tsum_eq]
  exact s.tsum_le_tsum h b.summable

def entries (p : I × I) := ⟪modeBasis I p.1,T (op a (modeBasis I p.2))⟫

theorem entry_sum (j : I) :
    HasSum (fun i => ‖entries T a (i,j)‖^2) (‖T (op a (modeBasis I j))‖^2) := by
  let y := T (op a (modeBasis I j))
  let b := modeBasis I
  have h : HasSum (fun i => ‖b.repr y i‖^2) (‖b.repr y‖^2) := by
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) (b.repr y))
  simpa only [HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map] using h

theorem entry_summable : Summable (fun p => ‖entries T a p‖^2) := by
  apply (Equiv.prodComm I I).summable_iff.mp
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun j => (entry_sum T a j).summable,?_⟩
  change Summable (fun j => ∑' i, ‖entries T a (i,j)‖ ^ 2)
  simp_rw [fun j => (entry_sum T a j).tsum_eq]
  exact (col_cost T a).1

def act : HSKernel I := ⟨entries T a,memℓp_gen (by simpa using entry_summable T a)⟩

theorem act_op : op (act T a) = T * op a := identify fun _ _ => rfl

theorem act_norm : ‖act T a‖ ≤ ‖T‖ * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (columns (act T a)).tsum_eq,act_op]
  exact (col_cost T a).2


end UV.CriticalWilson.LogDeficit

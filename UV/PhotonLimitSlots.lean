import UV.PhotonLimitReweight
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The full whitened probe Hilbert space and its countable dense span. This includes all nonzero spatial modes and the full time axis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
open scoped Classical
variable {I:Type}


abbrev Slots (I:Type):=ℓ²(I,ℝ)

theorem slots_separable (I:Type) [Countable I]:TopologicalSpace.SeparableSpace (Slots I):=by
  let f:I→Slots I:=fun i=>lp.single 2 i 1
  let L:=Submodule.span ℝ (range f)
  have z:=((Set.countable_range f).isSeparable.span (R:=ℝ)).closure
  refine TopologicalSpace.isSeparable_univ_iff.mp (z.mono fun x _=>?_)
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
  refine .of_forall fun s=>L.sum_mem (fun i _=>?_)
  have a:=L.smul_mem (x i) (show f i∈L from Submodule.subset_span (mem_range_self i))
  simpa [f,←lp.single_smul] using a

theorem slot_sum (x:Slots I):HasSum (fun i=>x i^2) (‖x‖^2):=by
  have h:Summable (fun i=>x i^2):=by
    simpa [Real.norm_eq_abs,sq_abs] using (lp.memℓp x).summable (by norm_num)
  apply h.hasSum_iff.mpr
  rw [←real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp [sq]

def slots {x:I→ℝ} (h:Summable (fun i=>x i^2)):Slots I:=
  ⟨x,memℓp_gen (by simpa [Real.norm_eq_abs,sq_abs] using h)⟩

variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {X:Ω→I→ℝ} (h:MeasurePreserving X μ (white I))

def whiteMap:Slots I→ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun u:=isonormal h u
  map_add' u v:=by
    rw [isonormal,isonormal,isonormal,
      ←(summand_summable h u (slot_sum u).summable).tsum_add
        (summand_summable h v (slot_sum v).summable)]
    refine tsum_congr fun i=>Lp.ext ?_
    simp only [summand]
    filter_upwards [((slot_lp h i).const_mul ((u+v) i)).coeFn_toLp,
      ((slot_lp h i).const_mul (u i)).coeFn_toLp,((slot_lp h i).const_mul (v i)).coeFn_toLp,
      Lp.coeFn_add (((slot_lp h i).const_mul (u i)).toLp _)
        (((slot_lp h i).const_mul (v i)).toLp _)] with a p q r s
    rw [p,s,Pi.add_apply,q,r,lp.coeFn_add,Pi.add_apply,add_mul]
  map_smul' c u:=by
    rw [isonormal,isonormal,RingHom.id_apply,
      ←(summand_summable h u (slot_sum u).summable).tsum_const_smul c]
    refine tsum_congr fun i=>Lp.ext ?_
    simp only [summand]
    filter_upwards [((slot_lp h i).const_mul ((c • u) i)).coeFn_toLp,
      ((slot_lp h i).const_mul (u i)).coeFn_toLp,
      Lp.coeFn_smul c (((slot_lp h i).const_mul (u i)).toLp _)] with a p q r
    rw [p,r,Pi.smul_apply,q,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  norm_map' u:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (isonormal_sq h u (slot_sum u).summable).trans (slot_sum u).tsum_eq


end UV.PhotonLimit

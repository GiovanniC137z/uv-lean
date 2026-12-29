import UV.RelativisticFlightTest

/-! Full characteristic functional on the time slab. This simultaneously fixes all finite-dimensional increment laws for the uncut flight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

variable {Q:ℝ→S} {R:ℝ}

instance (m:ℝ):SFinite (speeds m):=by rw [←rate_sum];infer_instance

theorem impulse_ae (hm:0<m) (T:ℝ) (q:Measurable Q) (b:∀ t,‖Q t‖≤R):
    ∀ᵐ w ∂law m T,Summable fun s=>segment (impulse Q) s w:=by
  refine terminal (p:=0) (c:=R) hm T (impulse_m q) ?_ ?_
  · intro i j w
    change ⟪jump j (change 0 i w),Q (time j (change 0 i w))⟫=_
    rw [jump_odd i j w,time_change]
    split
    · exact inner_neg_left ..
    rfl
  intro j w
  exact (norm_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)).trans_eq (mul_comm ..))

theorem all_response (hm:0<m) (T:ℝ) (q:Measurable Q) (b:∀ t,‖Q t‖≤R):
    HasSum (fun s=>∫ e,response Q e-1 ∂bins m T s)
      (-((∫ t,psi m ‖Q t‖ ∂slab T:ℝ):ℂ)):=by
  have i:=drag_i hm T q b
  have e: (∫ u,drag Q u ∂(speeds m).prod (slab T))=∫ t,psi m ‖Q t‖ ∂slab T:=by
    rw [integral_prod_symm _ i]
    unfold drag
    simp_rw [loss_speed_mass hm]
  rw [←e,←rate_sum,Measure.prod_sum_left]
  rw [←rate_sum,Measure.prod_sum_left] at i
  simp_rw [bin_response m T _ q]
  exact ((hasSum_integral_measure i).mapL Complex.ofRealCLM).neg

theorem generate (m T:ℝ) (q:Measurable Q) (D:Finset ℕ):
    (∫ w,cis (batch (impulse Q) D w) ∂law m T)=
      Complex.exp (∑ s∈D,∫ e,response Q e-1 ∂bins m T s):=by
  rw [←fourier (bins m T) _ (response_m q) (fun _=>response_i q)]
  refine integral_congr_ae (.of_forall fun w=>?_)
  simp only [batch,segment,impulse,cis,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,
    Config.tensor,response,jump,time,mark]

theorem characteristic (hm:0<m) (T:ℝ) (q:Measurable Q) (b:∀ t,‖Q t‖≤R):
    (∫ w,cis (packet (impulse Q) w) ∂law m T)=
      Complex.exp (-((∫ t,psi m ‖Q t‖ ∂slab T:ℝ):ℂ)):=by
  have t:=tendsto_integral_of_dominated_convergence (μ:=law m T)
    (F:=fun n w=>cis (batch (impulse Q) (Finset.range n) w))
    (f:=fun w=>cis (packet (impulse Q) w)) (fun _=>1)
    (fun _=>(cis_ct.measurable.comp
      (Finset.measurable_sum _ fun i _=>segment_m (impulse_m q) i)).aestronglyMeasurable)
    (integrable_const _) (fun _=>.of_forall fun _=>(cis_norm _).le)
    ((impulse_ae hm T q b).mono fun _ h=>cis_ct.continuousAt.tendsto.comp h.hasSum.tendsto_sum_nat)
  simp_rw [generate m T q] at t
  exact tendsto_nhds_unique t
    (Complex.continuous_exp.continuousAt.tendsto.comp (all_response hm T q b).tendsto_sum_nat)


end UV.Flight

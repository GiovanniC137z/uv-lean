import UV.OpticalEndpointGapUniform

/-! The direct sum over precisely the nonzero angular sectors. A trace preparation is given by the columns of any nonzero Hilbert–Schmidt square root, with no restriction to diagonal angular mixtures. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

abbrev Sector := {j:ℤ // j≠0}
abbrev Vector := lp (fun _ : Sector=>RadialL2) 2

theorem vector_sq (v:Vector) : HasSum (fun j:Sector=>‖v j‖^2) (‖v‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) v

theorem vector_two (v:Vector) : MemLp (fun j:Sector=>‖v j‖) 2 Measure.count := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    integrable_count_iff]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (vector_sq v).summable

theorem pair_sum (v w:Vector) :
    Integrable (fun j:Sector=>‖v j‖*‖w j‖) Measure.count ∧
    (∫ j:Sector,‖v j‖*‖w j‖ ∂Measure.count)≤‖v‖*‖w‖ := by
  refine ⟨(vector_two v).integrable_mul (vector_two w),?_⟩
  have a:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun j=>‖v j‖) (g:=fun j=>‖w j‖)
    (ae_of_all Measure.count fun _=>norm_nonneg _) (ae_of_all Measure.count fun _=>norm_nonneg _)
    (by simpa using vector_two v) (by simpa using vector_two w)
  have z (x:Vector) : (∫ j:Sector,‖x j‖^2 ∂Measure.count)=‖x‖^2 := by
    rw [integral_countable' ((vector_two x).integrable_sq)]
    simpa only [count_real_singleton,one_smul] using (vector_sq x).tsum_eq
  simpa only [rpow_two,←sqrt_eq_rpow,z,sqrt_sq (norm_nonneg _)] using a

structure Trace where
  col : ℕ→Vector
  hs : Summable (fun i=>‖col i‖^2)
  live : ∃ i,col i≠0

def columns (b:HilbertBasis ℕ ℂ Vector) (S:Vector→L[ℂ] Vector)
    (h:S≠0) (hs:Summable (fun i=>‖S (b i)‖^2)) : Trace where
  col i:=S (b i)
  hs:=hs
  live:=by
    by_contra! hz
    apply h
    apply ContinuousLinearMap.ext
    intro x
    have e:=(b.hasSum_repr x).mapL S
    have z:HasSum (fun _ : ℕ=>(0:Vector)) (S x) := by
      simpa only [map_smul,hz,smul_zero] using e
    exact z.unique hasSum_zero

variable {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν]
abbrev Fibres (Y:Type) := Sector→RadialL2→RadialL2→Y→ℂ
def diagonal (A:Fibres Y) (v w:Vector) (q:Sector × Y):=A q.1 (v q.1) (w q.1) q.2
def prepared (A:Fibres Y) (d:Trace) (q:ℕ × Sector × Y):=
  diagonal A (d.col q.1) (d.col q.1) q.2

def BoundedFibres (A:Fibres Y) (ν:Measure Y) :=
  (∀ j v w,Measurable (A j v w)) ∧ ∃ D:ℝ,0≤D ∧ ∀ j v w,
    Integrable (A j v w) ν ∧ (∫ q,‖A j v w q‖ ∂ν)≤‖v‖*(D*‖w‖)

theorem direct_bound {A:Fibres Y} (h:BoundedFibres A ν) :
    ∃ D:ℝ,0≤D ∧ ∀ v w:Vector, Integrable (diagonal A v w) (Measure.count.prod ν) ∧
      (∫ q,‖diagonal A v w q‖ ∂Measure.count.prod ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨m,D,u,b⟩:=h
  refine ⟨D,u,fun v w=>?_⟩
  have g:Measurable (diagonal A v w):=measurable_from_prod_countable_right
    (fun j=>m j (v j) (w j))
  have f:=((pair_sum v w).1).const_mul D
  have e (j:Sector) : ‖∫ q,‖diagonal A v w (j,q)‖ ∂ν‖≤D*(‖v j‖*‖w j‖) := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    exact (b j (v j) (w j)).2.trans_eq (by ring)
  have i : Integrable (diagonal A v w) (Measure.count.prod ν) :=
    (integrable_prod_iff g.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun j=>(b j (v j) (w j)).1,f.mono' (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ e)⟩
  refine ⟨i,?_⟩
  rw [integral_prod _ i.norm]
  refine (integral_mono i.norm.integral_prod_left f (fun j=>(le_abs_self _).trans (e j))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (pair_sum v w).2 u).trans_eq (by ring)

theorem trace_bound {A:Fibres Y} (h:BoundedFibres A ν) (d:Trace) :
    Integrable (prepared A d) (Measure.count.prod (Measure.count.prod ν)) := by
  have m:Measurable (prepared A d) := measurable_from_prod_countable_right fun i=>
    measurable_from_prod_countable_right fun j=>h.1 j (d.col i j) (d.col i j)
  obtain ⟨D,_,b⟩:=direct_bound h
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun i=>(b (d.col i) (d.col i)).1,integrable_count_iff.mpr ?_⟩
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (d.hs.mul_left D)
  intro i
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  exact (b (d.col i) (d.col i)).2.trans_eq (by ring)

end Gap

end UV.OpticalMoment

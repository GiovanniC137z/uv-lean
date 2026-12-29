import UV.MagneticConversionClusterIntegrated

/-! One-sided spin and transverse Maxwell time propagation with the coincidence convention specified on each individual contraction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

def chronological (T:ℝ) (n:ℕ):Set (Fin n→ℝ):=
  Icc (0:Fin n→ℝ) (fun _=>T) ∩ {t|Monotone t}

def times (T:ℝ) (n:ℕ):Measure (Fin n→ℝ):=volume.restrict (chronological T n)

instance time_finite (T:ℝ) (n:ℕ):IsFiniteMeasure (times T n):=by
  apply isFiniteMeasure_restrict.mpr
  exact ((measure_mono (μ:=volume) (show chronological T n⊆Icc (0:Fin n→ℝ) (fun _=>T) from inter_subset_left)).trans_lt
    isCompact_Icc.measure_lt_top).ne

theorem chronological_m (T:ℝ) (n:ℕ):MeasurableSet (chronological T n):=by
  apply MeasurableSet.inter measurableSet_Icc
  have e:{t:Fin n→ℝ|Monotone t}=⋂ i,⋂ j,⋂ (_:i≤j),{t:Fin n→ℝ|t i≤t j}:=by
    ext t
    simp only [mem_setOf_eq,mem_iInter]
    exact ⟨fun h _ _ r=>h r,fun h _ _ r=>h _ _ r⟩
  rw [e]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter
    fun _=>measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

def forward (eq:Bool) (m s t:ℝ) (k:S):ℂ:=
  if s<t ∨ (s=t ∧ eq) then (exp (-((t-s)*√(m^2+‖k‖^2))):ℂ) else 0

theorem forward_le (eq:Bool) (m s t:ℝ) (k:S):‖forward eq m s t k‖≤1:=by
  unfold forward
  split_ifs with u
  · have a:s≤t:=u.elim le_of_lt fun p=>le_of_eq p.1
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr a) (sqrt_nonneg _))
  simp

theorem forward_m {α:Type} [MeasurableSpace α] (eq:Bool) (m:ℝ) {s t:α→ℝ} {k:α→S}
    (a:Measurable s) (b:Measurable t) (c:Measurable k):
    Measurable (fun z=>forward eq m (s z) (t z) (k z)):=by
  have g:MeasurableSet {z|s z<t z ∨ (s z=t z ∧ eq)}:=
    (measurableSet_lt a b).union ((measurableSet_eq_fun a b).inter (MeasurableSet.const _))
  exact Measurable.ite g (by fun_prop) measurable_const


end Cluster
end UV.Conversion

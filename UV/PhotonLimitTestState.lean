import UV.PhotonLimitEncode

/-! Coordinate measurability gives measurability of every continuous test on the compact character space by a countable approximation for each test. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule


structure State (D:Law) (F:Type) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] where
  z:D.Ω→WeakDual ℝ F
  measurable:∀ f,Measurable (fun ω=>z ω f)

omit [Module ℝ F] [TopologicalSpace F] in
theorem near (a:C(Space F,ℂ)):∃ v:ℕ→C(Space F,ℂ),
    (∀ n,v n∈span ℂ (range coordinate)) ∧ Tendsto v atTop (𝓝 a):=by
  apply mem_closure_iff_seq_limit.mp
  change a∈(span ℂ (range coordinate)).topologicalClosure
  rw [dense_coord]
  exact mem_top

namespace State
variable (R:State D F)
def atSample (a:C(Space F,ℂ)) (ω:D.Ω):=a (encode (R.z ω))
def avg (a:C(Space F,ℂ)):=∫ ω,R.atSample a ω ∂D.μ
def char (f:F):=R.avg (coordinate f)

theorem coord_m (f:F):Measurable (R.atSample (coordinate f)):=by
  change Measurable (fun ω=>SlabPhoton.Vacuum.character (R.z ω f))
  have c:Continuous SlabPhoton.Vacuum.character:=by unfold SlabPhoton.Vacuum.character;fun_prop
  exact c.measurable.comp (R.measurable _)

theorem finite_m {a:C(Space F,ℂ)} (h:a∈span ℂ (range coordinate)):
    Measurable (R.atSample a):=by
  induction h using span_induction with
  | mem a e =>
    obtain ⟨i,rfl⟩:=e
    exact R.coord_m i
  | zero => exact measurable_const
  | add _ _ _ _ h g => exact h.add g
  | smul z _ _ h => exact h.const_mul z

theorem test_m (a:C(Space F,ℂ)):Measurable (R.atSample a):=by
  obtain ⟨v,b,t⟩:=near a
  exact measurable_of_tendsto_metrizable (fun n=>R.finite_m (b n))
    (tendsto_pi_nhds.mpr fun x=>((continuous_eval_const (encode (R.z x))).tendsto a).comp t)
theorem test_int (a:C(Space F,ℂ)):Integrable (R.atSample a) D.μ:=
  Integrable.of_bound (R.test_m a).aestronglyMeasurable ‖a‖
    (ae_of_all _ (fun _=>a.norm_coe_le_norm _))

theorem avg_dist (a b:C(Space F,ℂ)):dist (R.avg a) (R.avg b)≤dist a b:=by
  rw [avg,avg,dist_eq_norm,←integral_sub (R.test_int a) (R.test_int b)]
  refine (norm_integral_le_of_norm_le_const (C:=dist a b) ?_).trans (by simp)
  filter_upwards with ω
  rw [←dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist _
end State

end Testing
end UV.PhotonLimit

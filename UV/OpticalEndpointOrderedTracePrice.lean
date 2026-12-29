import UV.OpticalEndpointOrderedControl
import UV.OpticalEndpointOrderedPolygon

/-! An absolute estimate on the entire cycle integral before integrating the time coordinates or spatial sites. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

open SlabKernel

variable {X:Type} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]

def absoluteKernel (P:Bounded X) : Bounded X where
  val x y:=‖P.val x y‖
  measurable:=Complex.measurable_ofReal.comp P.measurable.norm
  bound:=P.bound
  nonneg:=P.nonneg
  bounded x y:=by simpa using P.bounded x y

theorem abs_val (P:Bounded X) (x y:X) : ‖(absoluteKernel P).val x y‖=‖P.val x y‖ := by
  simp [absoluteKernel]

variable {r:ℝ} (P N:Bounded X) (hr:0≤r)
    (a:∀ x,(∫ y,‖P.val x y‖ ∂μ)≤r) (b:∀ x,(∫ y,‖N.val x y‖ ∂μ)≤r)
    {F:X→ℝ} (h:Integrable F μ) (z:∀ x,0≤F x) (c:∀ x y,‖N.val y x‖≤F x)

include hr a b h z c in
theorem cycle_anchor (n:ℕ) :
    ‖∫ x,∫ y,(oddChain μ P N n).val x y * N.val y x ∂μ ∂μ‖ ≤
      ((r^2)^n*r)*(∫ x,F x ∂μ) := by
  let W:=oddChain μ P N n
  have d (x:X) : Integrable (fun y=>W.val x y) μ := Integrable.of_bound
    (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    W.bound (ae_of_all _ (W.bounded x))
  rw [←integral_const_mul]
  refine norm_integral_le_of_norm_le (h.const_mul _) (ae_of_all _ fun x=>?_ )
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ (fun _=>norm_nonneg _)) ((d x).norm.mul_const (F x))
    (ae_of_all _ fun y=>(norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (c x y)
      (norm_nonneg _)))).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (odd_row hr a b n x) (z x)

include hr a b h z c in
theorem anchored_word (n:ℕ) :
    (∫ v:Idx n→X,‖∏ j:Idx n,(cycleSlot N P j.val).val (v j) (v (finRotate _ j))‖
      ∂Measure.pi (fun _=>μ))≤((r^2)^n*r)*(∫ x,F x ∂μ) := by
  have d:=cycle_anchor (absoluteKernel P) (absoluteKernel N) hr
    (by simpa only [abs_val] using a) (by simpa only [abs_val] using b) h z
    (by simpa only [abs_val] using c) n
  rw [closed_cycle_vertex_integral] at d
  have e (v:Idx n→X) :
      (∏ j:Idx n,(cycleSlot (absoluteKernel N) (absoluteKernel P) j.val).val (v j) (v (finRotate _ j)))=
      ((‖∏ j:Idx n,(cycleSlot N P j.val).val (v j) (v (finRotate _ j))‖:ℝ):ℂ):=by
    rw [norm_prod,Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _=>by unfold cycleSlot;split <;> rfl
  simp_rw [e] at d
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at d
  exact (le_abs_self _).trans d

end SlabOrder

end UV.OpticalMoment

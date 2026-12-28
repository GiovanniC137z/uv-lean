import UV.PairDiracRepairEntries

/-! Pre-insertion values for the transfer determinant. At a marked time they differ from post-insertion values by exactly the identity. The jump cancels in the relative variation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre)

def before (T t s : ℝ) := if s<t then ret p T t s else adv p T t s

theorem before_bound {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖before p T t s‖ ≤ 2 := by
  by_cases h : s<t
  · have hi := green_bound p ht hs
    rw [green,if_pos h.le] at hi
    rw [before,if_pos h]
    exact hi
  rw [before,if_neg h,adv,norm_neg]
  refine sandwich_bound p (ht.1.trans ht.2) ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem before_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => before p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

theorem before_jump {T : ℝ} (ht : 0≤T) (t s : ℝ) :
    before p T t s = green p T t s - if s=t then 1 else 0 := by
  rcases lt_trichotomy s t with h|rfl|h
  · simp [before,green,h,h.le,h.ne]
  · rw [before,if_neg (lt_irrefl _),green,if_pos le_rfl,if_pos rfl]
    rw [←jump_diagonal p T ht s]
    abel
  · simp [before,green,h.not_gt,h.not_ge,h.ne']

theorem before_difference {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    before p T t s - before (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  rw [before_jump _ (ht.1.trans ht.2),before_jump _ (ht.1.trans ht.2),
    sub_sub_sub_cancel_right,insert_hop p ht hs]

theorem before_off {T : ℝ} (ht : 0≤T) (t : ℝ) (x : K) :
    Matrix.trace (before (empty p) T t t * alpha x) = 0 := by
  rw [before_jump _ ht,if_pos rfl,sub_mul,one_mul,Matrix.trace_sub,mixed_zero,
    off_trace,sub_zero]

def endpointGreen (pre : Bool) (T t s : ℝ) :=
  if pre then before p T t s else green p T t s

theorem endpoint_bound (pre : Bool) {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    ‖endpointGreen p pre T t s‖ ≤ 2 := by
  unfold endpointGreen
  split
  · exact before_bound p ht hs
  · exact green_bound p ht hs

theorem endpoint_meas (pre : Bool) (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => endpointGreen p pre T z.1 z.2) := by
  cases pre
  · exact green_meas p T
  · exact before_meas p T

end UV.FixedShell

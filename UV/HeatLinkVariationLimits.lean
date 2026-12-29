import UV.HeatLinkVariationBound
import UV.ZeroKuboRegularity

/-! Both background and direction can vary in a uniform limit. The physical weight and the logarithm are taken after this shift. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
variable {I : Type} {l : Filter I} {X Y : I → Connection b} {F B : Connection b}
  (hx : UniformField X l F) (hy : UniformField Y l B)
include hx hy

theorem shift_limit (t : ℝ) :
    UniformField (fun i => shift (X i) (Y i) t) l (shift F B t) := by
  intro c hc
  let r := c / (1+‖t‖)
  have z : 0 < r := by unfold r; positivity
  filter_upwards [hx r z,hy r z] with i h g
  intro x
  change ‖(X i).A x + t • (Y i).A x - (F.A x+t • B.A x)‖ ≤ c
  rw [add_sub_add_comm,←smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact (add_le_add (h x) (mul_le_mul_of_nonneg_left (g x) (norm_nonneg _))).trans_eq
    (by rw [←one_add_mul];exact mul_div_cancel₀ _ (by positivity))

theorem potential_limit (hb : Spaced b) (e m : ℝ) (ha : 0 < a) (t : ℝ) :
    Tendsto (fun i => potential (X i) (Y i) e ha m t) l (𝓝 (potential F B e ha m t)) :=
  log_limit hb ha e m (shift_limit hx hy t)

theorem difference_limit (hb : Spaced b) (e m : ℝ) (ha : 0 < a) (t : ℝ) :
    Tendsto (fun i => difference (X i) (Y i) e ha m t) l (𝓝 (difference F B e ha m t)) := by
  have h := potential_limit hx hy hb e m ha
  exact ((h t).add (h (-t))).sub ((h 0).const_mul 2)

omit hx hy in
theorem constant (P : Connection b) (l : Filter I) : UniformField (fun _ => P) l P :=
  fun _ h => Eventually.of_forall fun _ _ => by simpa only [sub_self,norm_zero] using h.le


end UV.HeatBulk.Variation

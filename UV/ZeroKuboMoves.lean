import UV.ZeroKuboBackground
import UV.ZeroKuboCell
import UV.ZeroKuboPeriod
import UV.ZeroKuboSegment

/-! Real slab directions are controlled in the physical L² measure. Translation of the fundamental cell does not change either quadratic bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R : ℝ} {hr : 0<R} {b : Frame} {U : ℝ}

theorem invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V → E) (hf : Continuous f)
    (hp : ∀ w : Net b,∀ x : V, f ((w:V)+x)=f x) (d : V) :
    (∫ x,f (x+d) ∂cellVolume b) = ∫ x,f x ∂cellVolume b := by
  have h (x : V) : f (ZSpan.fract b (x+d))=f (x+d) := by
    rw [←select_image,hp]
  simp_rw [← h]
  rw [←integral_map (roll b d).measurable.aemeasurable hf.aestronglyMeasurable,
    (roll b d).map_eq]

def diff (B : V → V) (x d : V) := B (x+d)-B x
structure Controlled (B : Connection (frame hr)) (U : ℝ) : Prop where
  nonneg : 0≤U
  base : (∫ x,‖B.A x‖^2 ∂cellVolume (frame hr))≤R^2*U
  move : ∀ d,(∫ x,‖diff B.A x d‖^2 ∂cellVolume (frame hr))≤‖d‖^2*U

variable {B : Connection (frame hr)} (hB : Controlled B U)

theorem diff_bound (F : Connection b) (x d : V) : ‖diff F.A x d‖≤2*F.M :=
  (norm_sub_le ..).trans ((add_le_add (F.hb _) (F.hb _)).trans_eq (two_mul _).symm)

theorem base_int (F : Connection b) (d : V) :
    Integrable (fun x => ‖F.A (x+d)‖^2) (cellVolume b) := by
  apply bounded_int _ ((F.ha.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    (B:=F.M^2)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.hb _) _

theorem diff_int (F : Connection b) (o d : V) :
    Integrable (fun x => ‖diff F.A (x+o) d‖^2) (cellVolume b) := by
  have hc := F.ha
  refine bounded_int _ (B:=(2*F.M)^2) (by unfold diff;fun_prop) ?_
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (diff_bound ..) _

include hB

theorem control_at (o : V) : (∫ x,‖B.A (x+o)‖^2 ∂cellVolume (frame hr)) ≤ R^2*U :=
  le_trans (invariant (b:=frame hr) (fun x => ‖B.A x‖^2) (B.ha.norm.pow _)
    (fun w x => by simp only [B.periodic w]) o).le hB.base

theorem control_diff (o d : V) :
    (∫ x,‖diff B.A (x+o) d‖^2 ∂cellVolume (frame hr)) ≤ ‖d‖^2*U := by
  have hc := B.ha
  apply le_trans _ (hB.move d)
  exact (invariant (b:=frame hr) (fun x => ‖diff B.A x d‖^2) (by unfold diff;fun_prop)
    (fun w x => by simp only [diff,add_assoc (w:V) x,B.periodic w]) o).le

end UV.SlabPhoton.Periodic

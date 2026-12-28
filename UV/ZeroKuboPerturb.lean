import UV.ZeroKuboVariations
import UV.ZeroKuboAverageLink
import UV.ZeroKuboContinuity

/-! Uniform control of the background implies convergence of the same Fredholm weight. This step is at fixed volume and does not truncate the winding series. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.RelativeSoft.Chord UV.CellSpectrum Cells UV.WilsonCharge
variable {b : Frame} {a c : ℝ} {F G : Connection b}
   (h : ∀ x,‖F.A x-G.A x‖ ≤ c)
include h

theorem phase_gap (e : ℝ) (x z : V) :
    ‖chordPhase e F.A x z-chordPhase e G.A x z‖ ≤ |e| * (c*‖z‖) := by
  let B := fun x => F.A x-G.A x
  have he : line F.A x z-line G.A x z = line B x z := by
    simp only [line,B,inner_sub_right]
    exact (intervalIntegral.integral_sub (line_int F x z) (line_int G x z)).symm
  let t := e*line B x z
  have hh : chordPhase e F.A x z-chordPhase e G.A x z =
      (unit t-1)*unit (e*line G.A x z) := by
    rw [sub_mul,one_mul,←unit_add,show t+e*line G.A x z=e*line F.A x z by
      unfold t; rw [←he];ring]
    rfl
  rw [hh,norm_mul,unit_size,mul_one]
  apply (unit_lip t).trans
  unfold t
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (line_size (A:=B) h x z) (abs_nonneg _)

theorem kernel_gap (hb : Spaced b) (ha : 0<a) (e : ℝ) (p q : SpinPoint) :
    ‖(UV.BoundedHop.kernel b ha F.toField 0 e).val p q -
      (UV.BoundedHop.kernel b ha G.toField 0 e).val p q‖ ≤
      |e| * c * expense a 1 := by
  have hc : 0≤c := (norm_nonneg _).trans (h 0)
  obtain ⟨hs,ht⟩ := folded_moment hb ha p.1 q.1 1
  let v := path (b:=b) p.1 q.1
  let f (A : V → V) (w : Net b) := liftedEntry a e A p.1 (v w) p.2 q.2
  have he (w) : ‖f F.A w-f G.A w‖ ≤ |e| * c * (‖v w‖^1*liftSize a (v w)) := by
    simp only [f,liftedEntry,← sub_mul,norm_mul,pow_one]
    have hk : ‖spinKernel a (v w) p.2 q.2‖ ≤ liftSize a (v w) := by
      rw [←spinHS_norm ha]
      exact PiLp.norm_apply_le (spinHS a (v w)) (p.2,q.2)
    exact (mul_le_mul (phase_gap h e p.1 (v w)) hk (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hh := (endpoint_entry_limit b ha e F.A p.1 q.1 p.2 q.2).sub
    (endpoint_entry_limit b ha e G.A p.1 q.1 p.2 q.2)
  simp only [UV.BoundedHop.kernel,entry_zero b ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show 0≤|e| *c by positivity))
  rw [←tsum_mul_left,←hh.tsum_eq]
  have hz := (hs.mul_left (|e| *c)).of_nonneg_of_le
    (fun w => norm_nonneg (f F.A w-f G.A w)) he
  exact (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum he (hs.mul_left _))

end UV.SlabPhoton.Periodic

import UV.ZeroKuboVacDisplace

/-! Control of a real transverse readout on the full basepoint domain. The constant does not depend on the slab endpoints or on the retained modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ} (hr : 0<R) (ha : 0<a)
  (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)

theorem timed_size (i : s) :
    Budget volume (timed hr Y d u i)
      ((1/freq R i)^2 * ‖signal Y i (ray d)‖^2) :=
  (response_size (freq_pos hr i) (signal Y i (ray d))).shift u

include ha
theorem phase_le (R : ℝ) (k : Mode) : ‖phase R a d w y k‖ ≤ ‖w‖ := by
  rw [phase,norm_mul,harmonic_unit,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact beam_le ha _ _ _ _

include hr
theorem phase_move (k : Mode) :
    ‖phase R a d w y k - phase R a d w 0 k‖ * |1/freq R k| ≤ ‖w‖*‖y‖ := by
  have hp := freq_pos hr k
  have h := harmonic_lip R k y 0
  rw [sub_zero] at h
  rw [phase,phase,←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hp)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h (beam_le ha _ _ _ _)
    (abs_nonneg _) (by positivity)) (one_div_pos.mpr hp).le)
  exact le_of_eq (by field_simp)

theorem baseline :
    Budget (full R) (spot hr a Y d w 0 0) ((‖w‖*R)^2*total Y) := by
  refine (channel hr Y (ray d) (fun i => phase R a d w 0 i) (timed hr Y d 0)
    (fun i => 1/freq R i) (‖w‖*R) (timed_cont hr Y d 0) (timed_size hr Y d 0) ?_).congr
      (spot_eq hr a Y d w 0 0)
  intro i
  rw [abs_of_pos (one_div_pos.mpr (freq_pos hr _))]
  exact mul_le_mul (phase_le ha d w 0 _ i) (freq_inv hr i) (one_div_pos.mpr (freq_pos hr _)).le
    (norm_nonneg _)

theorem moved_time :
    Budget (full R) (fun z => spot hr a Y d w y u z-spot hr a Y d w y 0 z)
      ((‖w‖*(2*|u|))^2*total Y) := by
  refine (channel hr Y (ray d) (fun i => phase R a d w y i)
    (fun i t => timed hr Y d u i t-timed hr Y d 0 i t)
    (fun _ => 2*|u|) (‖w‖*(2*|u|))
    (fun i => (timed_cont hr Y d u i).sub (timed_cont hr Y d 0 i)) ?_ ?_).congr
      (shift_clock hr a Y d w y u)
  · intro i
    simpa only [sub_zero] using response_move (freq_pos hr i) (signal Y i (ray d)) u 0
  intro i
  rw [abs_of_nonneg (show 0≤2*|u| by positivity)]
  exact mul_le_mul_of_nonneg_right (phase_le ha d w y R i) (by positivity)

theorem moved_space :
    Budget (full R) (fun z => spot hr a Y d w y 0 z-spot hr a Y d w 0 0 z)
      ((‖w‖*‖y‖)^2*total Y) :=
  (channel hr Y (ray d) (fun i => phase R a d w y i-phase R a d w 0 i) (timed hr Y d 0)
    (fun i => 1/freq R i) (‖w‖*‖y‖) (timed_cont hr Y d 0) (timed_size hr Y d 0)
    (fun i => phase_move hr ha d w y i)).congr (shift_location hr a Y d w y)

theorem movement :
    Budget (full R) (fun z => spot hr a Y d w y u z-spot hr a Y d w 0 0 z)
      (2*((‖w‖*(2*|u|))^2*total Y+(‖w‖*‖y‖)^2*total Y)) := by
  have hp := (spot_cont hr a Y d w y 0).measurable
  exact ((moved_time hr ha Y d w y u).add (moved_space hr ha Y d w y)
    ((spot_cont ..).measurable.sub hp) (hp.sub (spot_cont ..).measurable)).congr
      (fun _ => sub_add_sub_cancel ..)

end UV.SlabPhoton.Vacuum

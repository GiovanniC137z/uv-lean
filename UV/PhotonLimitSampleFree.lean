import UV.PhotonLimitFreeKernel

/-! A single integral formula controls all box radii. At a fixed volume we retain exactly the lattice sum, including omission of its zero mode. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


open Mesh
theorem sample_pair (S:Cell) (z w:Probe):
    ⟪S.sample z,S.sample w⟫=∫ q,elem z w (snap S.R q):=by
  have a:= (free_inv S).density (S.free_coherent z.2.2 w.2.2) z.2.1 w.2.1 z.1 w.1
    (M:=‖z.2.2‖*‖w.2.2‖) (by positivity) (fun k=>by rw [free_echo];exact core_abs ..)
  refine a.trans (integral_congr_ae (ae_of_all _ fun q=>?_))
  change _=elem z w (snap S.R q)
  rw [profile]
  rcases lift_eq S.R (fun k=>S.echo trivialMap k z.2.2 w.2.2 (z.1-w.1)) q with b|⟨k,r,e⟩
  · rw [b.1,b.2,mul_zero,elem_zero]
  rw [e,r,free_echo]
  rfl

theorem sample_int (S:Cell) (z w:Probe):Integrable (fun q=>elem z w (snap S.R q)):=by
  refine (wall_int.mul_const (‖z.2.2‖*‖w.2.2‖)).mono'
    ((elem_m ..).comp (snap_m S.R)).aestronglyMeasurable ?_
  filter_upwards [no_zero] with q a
  exact (elem_le ..).trans (mul_le_mul_of_nonneg_right (fuel_le S.hr a) (by positivity))

theorem uniform_sq (S:Cell) (z:Probe):‖S.sample z‖^2≤(∫ q,wall q)*(‖z.2.2‖*‖z.2.2‖):=by
  rw [←real_inner_self_eq_norm_sq,sample_pair,←integral_mul_const]
  apply integral_mono_ae (sample_int ..) (wall_int.mul_const _)
  filter_upwards [no_zero] with q a
  apply (le_abs_self _).trans
  exact (elem_le ..).trans (mul_le_mul_of_nonneg_right (fuel_le S.hr a) (by positivity))


end Cell
end UV.PhotonLimit

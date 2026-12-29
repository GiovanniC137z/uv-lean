import UV.HeatBulkMagneticSlice
import UV.HeatBulkMagneticSquare
import UV.ZeroMagneticObstruction

/-! At low squared carrier frequency the same packet has a strict deficit throughout its annulus. It lies strictly below the reciprocal at the actual first moment. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace Annulus
variable (A:Annulus M)

variable {q k}
def cap (x:ℝ):=(1-M.c*M.e^2)/(x+A.b)
theorem gap {x:ℝ} (p:0<x):A.cap x<1/(x+A.moment):=by
  have l:=lt_trans A.width A.narrow
  have d:0<M.c*M.e^2:=pos_of_mul_pos_left l A.pos.le
  exact MagneticObstruction.gap p A.pos A.moment_bounds.1 d A.narrow A.moment_bounds.2

theorem cap_bound (c:0<q^2) (l:q^2<A.b) (b:M.Bounds (join q k) (K (join q k))):
    kernel K A.g q k≤A.cap (q^2)*A.g.weight k:=by
  by_cases z:A.g.val k=0
  · have h:K (join q k) 0 0=0:=by
      have a:=(b.bracket 0).2
      simp only [Model.high,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_div,mul_zero] at a
      exact le_antisymm a (b.nonneg _)
    rw [kernel,A.empty k z,A.zero k z,h,mul_zero,mul_zero]
  obtain ⟨p,u⟩:=A.localize k z
  have f:‖join q k‖<M.r:=by
    have h:=M.reg.radius
    have d:‖join q k‖^2<M.r^2:=(length q k).trans_lt ((add_lt_add l u).trans A.small)
    exact lt_of_pow_lt_pow_left₀ 2 h.le d
  have y:=mul_le_mul_of_nonneg_left (b.shortage f _ (A.g.orth q k)) spatial_pos.le
  rw [length] at y
  refine y.trans ?_
  have t:=sub_pos.mpr M.reg.scale
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (mul_nonneg t.le (sq_nonneg _)) (add_pos c A.pos)
    (add_le_add le_rfl p.le)) spatial_pos.le).trans_eq ?_
  unfold cap Window.weight
  ring

include H in
theorem soft (c:0<q^2) (l:q^2<A.b) (r:Regular M K q):signal K A.g q≤A.cap (q^2):=by
  have z:=integral_mono_ae (A.slice_int H c r) (A.g.w_int.const_mul (A.cap (q^2)))
    (r.mono fun _=>A.cap_bound c l)
  rwa [integral_const_mul,A.normalized,mul_one] at z
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

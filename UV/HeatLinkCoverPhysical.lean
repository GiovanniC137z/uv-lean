import UV.HeatLinkCoverTorus
import UV.ZeroKuboPeriod

/-! The square torus of period 2πR. At each real charge the periodized inverse remainder is an absolutely convergent winding sum of continuous spin matrices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)

open scoped Matrix.Norms.L2Operator
variable {r : ℝ} (hr : 0<r) (h : 1 ≤ r)
variable (F : Connection (frame hr)) (hv : 0<v)

include h in
theorem blocks (x y : V) :
    Summable (fun w : Net (frame hr) =>
      ‖field ha e hv F x ((w:V)+y)‖) ∧
    (∑' w : Net (frame hr), ‖field ha e hv F x ((w:V)+y)‖) ≤
      (4*cost a v)*v⁻¹^2 * ceiling (rate a v) := by
  have C := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (cost_nn a hv)) (sq_nonneg v⁻¹)
  obtain ⟨i,p⟩ := packed (period_gap hr h) (rate_pos a hv) (y-x)
  have c (w : Net (frame hr)) :
      ‖field ha e hv F x ((w:V)+y)‖ ≤
        4*cost a v*v⁻¹^2 * fade (rate a v) ((w:V)+(y-x)) := by
    rw [←add_sub_assoc,fade,norm_sub_rev]
    exact exponential ha e F.ha F.periodic hv le_rfl _ _
  have z := (i.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) c
  refine ⟨z,(z.tsum_le_tsum c (i.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left p C

include h in
theorem physical_torus (f : SpinSpace (frame hr)) :
    (massiveInverse hv (full_skew ha e F.ha F.periodic) f : SpinPoint → ℂ)
      =ᵐ[spinVolume (frame hr)] fun x =>
      v⁻¹ • f x + ∫ y : SpinPoint,(∑' w : Net (frame hr),
        field ha e hv F x.1 ((w:V)+y.1) x.2 y.2)*f y ∂spinVolume (frame hr) :=
  torus_kernel ha e F.ha F.periodic hv (period_gap hr h) f

end UV.SlabPhoton.Cover

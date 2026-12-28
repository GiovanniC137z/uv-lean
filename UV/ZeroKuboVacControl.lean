import UV.ZeroKuboVacMotion
import UV.ZeroKuboVacCoulomb

/-! The same two bounds hold on the full physical readout after summing the six transverse and two scalar channels. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ} (hr : 0<R) (ha : 0<a)
  (Y : Coords s n)

def fields (hr : 0<R) (a : ℝ) (Y : Coords s n) : Background R where
  field := A hr a Y
  scalarPart := φ R a Y
  cf := A_cont hr a Y
  cs := φ_cont a Y R
  pf t x k := A_period hr a Y t k x
  ps t x k := φ_period hr a Y t k x

theorem assemble (a : ℝ) (w y : Spatial) (u : ℝ) (z : TwoBandPoint) :
    (∑ d,spot hr a Y d w y u z)=(fields hr a Y).field (z.1+u,z.2+y) w := by
  simp only [fields,A,ContinuousLinearMap.sum_apply,spot]

theorem combine_scalar (a : ℝ) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :
    (∑ r,vertical (scalarLine R a Y r) u v y z)=vertical (φ R a Y) u v y z := by
  simp only [φ,vertical]
  rw [intervalIntegral.integral_finset_sum]
  intro r _
  exact ((scalar_cont a Y R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..

include ha
theorem physical_control : Control (fields hr a Y) (total Y) := by
  have hd (d w y u) := (spot_cont hr a Y d w y u).measurable
  have hc : (Fintype.card Ray:ℝ)^2=36 := by norm_num [Ray]
  refine ⟨total_nn Y,fun w => ?_,fun w y u => ?_,fun u v y => ?_⟩
  · have h := budget_total (fun d => hd d w 0 0) (fun d => baseline hr ha Y d w)
    rw [hc] at h
    exact h.congr (fun z => by rw [assemble];simp)
  · have h := budget_total
      (fun d => (hd d w y u).sub (hd d w 0 0)) (fun d => movement hr ha Y d w y u)
    rw [hc] at h
    have hu := total_nn Y
    apply Budget.weaken (h.congr (g:=travel (fields hr a Y) w y u) (fun z => ?_))
    · have hl : 0≤‖w‖^2*|u| *‖y‖*total Y := by positivity
      nlinarith only [hl,show 0≤‖w‖^2*|u|^2*total Y by positivity,
        show 0≤‖w‖^2*‖y‖^2*total Y by positivity]
    simp only [←Finset.sum_sub_distrib,assemble,travel,add_zero,Prod.mk.eta]
  have hm (r a') := (vertical_cont (scalar_cont a Y R r) u v a').measurable
  have h := budget_total (fun r => (hm r y).sub (hm r 0)) (vertical_mode hr ha Y u v y)
  rw [show (Fintype.card Bool:ℝ)^2=4 by norm_num] at h
  exact h.congr fun z => by
    rw [←Finset.sum_sub_distrib,combine_scalar,combine_scalar]
    rfl

end UV.SlabPhoton.Vacuum

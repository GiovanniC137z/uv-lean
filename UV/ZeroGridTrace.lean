import UV.ZeroGridPolarization
import UV.ZeroCellPeriod

/-! Absolute summability and comparison for the spin trace. The continuum integral of each translated difference vanishes by translation invariance. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridTraceMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridTraceBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


def spin (f : K → M) (x : K) := (f x).trace

theorem trace_cost (h : Box true C f) : Integrable (spin f) ∧ ‖∫ k,spin f k‖ ≤ 4*C := by
  have hh := h.base.mass rfl
  have hc := hh.1.norm.const_mul 4
  have he (k : K) : ‖spin f k‖ ≤ 4*‖f k‖ := wilson_trace_le_opnorm _
  have hi : Integrable (spin f) :=
    hc.mono' ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
      h.base.meas).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ((integral_mono hi.norm hc he).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh.2 (by norm_num)

variable {d : ℝ} (hd : 0<d) (hd' : d≤1)
include hd hd'

theorem trace_charge (h : Box true C f) (a : K) :
    Summable (fun j => spin f (boxMomentum d j+a)) ∧ ‖series d (spin f) a‖ ≤ 4*C := by
  let u (j : TorusMode) := spin f (boxMomentum d j+a)
  have hd4 := pow_pos hd 4
  have hc (s : Finset TorusMode) : ∑ j∈s, ‖u j‖ ≤ 4*C/d^4 := by
    rw [le_div_iff₀ hd4,mul_comm]
    calc
      _ ≤ d^4 * (∑ j∈s,4*‖f (boxMomentum d j+a)‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => wilson_trace_le_opnorm _)) hd4.le
      _ ≤ _ := by
        rw [← Finset.mul_sum,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h.grid rfl _ hd hd' a s) (by norm_num)
  have hu : Summable (fun j => ‖u j‖) := summable_of_sum_le (fun _ => norm_nonneg _) hc
  have hn : ∑' j, ‖u j‖ ≤ 4*C/d^4 := le_of_tendsto hu.hasSum (.of_forall hc)
  refine ⟨hu.of_norm,?_⟩
  rw [series,norm_smul,Real.norm_of_nonneg hd4.le,mul_comm]
  exact (le_div_iff₀ hd4).mp ((norm_tsum_le_tsum_norm hu).trans hn)

theorem difference_charge (h : Box true C f) (y : K) :
    series d (spin (diff y f)) 0 - (∫ z,spin (diff y f) z) =
      series d (spin f) y - series d (spin f) 0 := by
  have hf := (trace_cost h).1
  have he (k : K) : spin (diff y f) k = spin f (k+y) - spin f k :=
    Matrix.trace_sub _ _
  rw [show (∫ z,spin (diff y f) z) = ∫ z,spin f (z+y)-spin f z from integral_congr_ae (ae_of_all _ he)]
  rw [integral_sub (hf.comp_add_right _) hf,integral_add_right_eq_self,sub_self,sub_zero]
  unfold series
  rw [←smul_sub,←((trace_charge hd hd' h y).1.tsum_sub (trace_charge hd hd' h 0).1)]
  congr 1
  apply tsum_congr
  intro j
  simp only [he,add_zero]

end UV.ChargedGrid
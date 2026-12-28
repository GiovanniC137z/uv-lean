import UV.ZeroShiftPacket
import UV.HeatLinkLogBridge

/-! Simultaneous continuum and translated grid bounds. A single localized factor suffices for the product, and the bound holds off the reciprocal lattice as well. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridBoundMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridBoundBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


structure Box (b : Bool) (C : ℝ) (f : K → M) : Prop where
  base : Cap b C f
  grid : b=true → ∀ d : ℝ, 0<d → d≤1 → ∀ (a : K) (s : Finset TorusMode),
    d^4 * (∑ j∈s, ‖f (boxMomentum d j+a)‖) ≤ C

theorem Box.nn (h : Box b C f) : 0≤C := h.base.nonneg

theorem Box.mono (h : Box b C f) (he : C≤D) : Box b D f :=
  ⟨h.base.mono he, fun hb d hd hd' a s => (h.grid hb d hd hd' a s).trans he⟩

theorem Box.forget (h : Box true C f) : Box false C f :=
  ⟨⟨h.base.meas,h.base.bd,by simp⟩,by simp⟩

theorem Box.shift (h : Box b C f) (y : K) : Box b C (fun x => f (x+y)) := by
  refine ⟨⟨h.base.meas.comp (measurable_id.add_const _),fun _ => h.base.bd _,fun hb => ?_⟩,
    fun hb d hd hd' a s => ?_⟩
  · refine ⟨(h.base.mass hb).1.comp_add_right _,?_⟩
    rw [integral_add_right_eq_self (fun x => ‖f x‖)]
    exact (h.base.mass hb).2
  · simpa only [add_assoc] using h.grid hb d hd hd' (a+y) s

theorem Box.neg (h : Box b C f) : Box b C (-f) :=
  ⟨h.base.minus, fun hb d hd hd' a s => by simpa using h.grid hb d hd hd' a s⟩

theorem Box.add (h : Box b C f) (j : Box b D g) : Box b (C+D) (f+g) := by
  refine ⟨h.base.add j.base,fun hb d hd hd' a s => ?_⟩
  have e := add_le_add (h.grid hb d hd hd' a s) (j.grid hb d hd hd' a s)
  rw [←mul_add,←Finset.sum_add_distrib] at e
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun _ _ => norm_add_le ..)) (by positivity)) e

theorem Box.scale (h : Box b C f) (u : ℝ) : Box b (|u| *C) (u • f) := by
  refine ⟨h.base.scale u,fun hb d hd hd' a s => ?_⟩
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,←Finset.mul_sum,
    mul_left_comm (d^4) |u|]
  exact mul_le_mul_of_nonneg_left (h.grid hb d hd hd' a s) (abs_nonneg u)

theorem Box.mul (h : Box b C f) (j : Box c D g) : Box (b || c) (C*D) (f*g) := by
  refine ⟨h.base.mul j.base,fun hb d hd hd' a s => ?_⟩
  rcases Bool.or_eq_true_iff.mp hb with hh|hh
  · have e := mul_le_mul_of_nonneg_right (h.grid hh d hd hd' a s) j.nn
    rw [mul_assoc,Finset.sum_mul] at e
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)) e
    exact fun _ _ => (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (j.base.bd _) (norm_nonneg _))
  · have e := mul_le_mul_of_nonneg_left (j.grid hh d hd hd' a s) h.nn
    rw [mul_left_comm,Finset.mul_sum] at e
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)) e
    exact fun _ _ => (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (h.base.bd _) (norm_nonneg _))

end UV.ChargedGrid
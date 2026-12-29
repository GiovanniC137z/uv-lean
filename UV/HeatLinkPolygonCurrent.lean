import UV.HeatLinkPolygonGradient
import UV.HeatLinkPolygonNorm

/-! The lift is a sequence of oriented steps. Circulation is the sum of the original chord integrals, with the base value and its winding retained exactly. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable (hr : 0 < R)
local notation "μR" => HeatLinkMarks.cellVolume (frame hr)
open UV.RelativeSoft.Chord
variable {n : ℕ} (B : Connection (frame hr)) (z : Fin n → V)

def start (z : Fin n → V) (i : Fin n) := ∑ j ∈ Finset.Iio i,z j
def length (z : Fin n → V) := ∑ i, ‖z i‖
def J (z : Fin n → V) (x : V) := ∑ i, line B.A (start z i+x) (z i)
def leftOver (z : Fin n → V) := ∑ i,residual B.A 0 (start z i) (z i)
def baseTerm (w : V) (x : V) := ⟪w,B.A x⟫

theorem length_nn : 0 ≤ length z := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem prefix_length (i : Fin n) : ‖start z i‖ + ‖z i‖ ≤ length z := by
  refine (add_le_add (norm_sum_le (Finset.Iio i) z) (le_refl _)).trans ?_
  rw [Finset.sum_Iio_add_eq_sum_Iic]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => norm_nonneg _)

theorem line_residual (d step x : V) :
    residual B.A 0 d step x = line B.A (d+x) step - ⟪step,B.A x⟫ := by
  simpa using residual_eq B 0 d step x 0

theorem residual_cont (d step : V) : Continuous (residual B.A 0 d step) := by
  have e : residual B.A 0 d step = fun x => line B.A (d+x) step - ⟪step,B.A x⟫ :=
    funext (line_residual hr B d step)
  have h := B.ha
  rw [e]
  apply Continuous.sub _ (continuous_const.inner h)
  unfold line
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem split_current {w : V} (cl : ∑ i,z i = w) :
    J hr B z = leftOver hr B z + baseTerm hr B w := by
  subst w
  funext x
  simp only [J,leftOver,baseTerm,Pi.add_apply,Finset.sum_apply,line_residual,sum_inner,
    Finset.sum_sub_distrib,sub_add_cancel]


end UV.SlabPhoton.Polygon

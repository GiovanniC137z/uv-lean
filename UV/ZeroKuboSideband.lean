import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboHaar
import UV.ZeroKuboAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The two real Fourier slots at k and −k rotate together under physical translation. Only nonzero momenta enter. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private negativeMode firstActive_neg firstActive_nonzero from UV.ContinueCurvatureModes

def mate (k : MeanZeroMode) : MeanZeroMode := ⟨-k.1,neg_ne_zero.mpr k.2⟩
theorem mate_injective : Function.Injective mate :=
  fun _ _ h => Subtype.ext (neg_injective (congrArg Subtype.val h))
theorem reverse_phase (k : TorusMode) (x : V) : phaseLinear (-k) x= -phaseLinear k x := by
  simp [phaseLinear_apply,Finset.sum_neg_distrib]

theorem shape_read (R : ℝ) (k : MeanZeroMode) (x : V) :
    shape R k x = if 0<k.1 (firstActive k) then sqrt 2*cos (phaseLinear k (R⁻¹ • x))
      else -sqrt 2*sin (phaseLinear k (R⁻¹ • x)) := by
  rw [shape,chart,realTorusMode_cover_eq,modeOnCover]
  split
  · rfl
  dsimp only
  rw [reverse_phase,Real.sin_neg,smul_eq_mul,mul_neg,neg_mul]

def turn (R : ℝ) (d : V) (k : MeanZeroMode) := phaseLinear k (R⁻¹ • d)
def horizontal (R : ℝ) (d : V) (k : MeanZeroMode) := cos (turn R d k)-1
def vertical (R : ℝ) (d : V) (k : MeanZeroMode) := -sin (turn R d k)

theorem sideband (R : ℝ) (k : MeanZeroMode) (x d : V) :
    shape R k (x+d)-shape R k x =
      horizontal R d k*shape R k x + vertical R d k*shape R (mate k) x := by
  have hm : firstActive (mate k)=firstActive k := firstActive_neg k
  have hk := firstActive_nonzero k
  simp only [horizontal,vertical,turn,shape_read,hm,show (mate k).1= -k.1 from rfl,
    Pi.neg_apply,reverse_phase,Real.cos_neg,Real.sin_neg,smul_add,map_add,Real.cos_add,
    Real.sin_add]
  rcases lt_or_gt_of_ne hk with hs|hs
  · rw [if_neg hs.not_gt,if_neg hs.not_gt,if_pos (neg_pos.mpr hs)];ring
  · rw [if_pos hs,if_pos hs,if_neg (not_lt_of_ge (neg_nonpos.mpr hs.le))];ring

theorem turn_size {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |turn R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [turn,←Real.norm_eq_abs]
  apply ((phaseLinear k).le_opNorm _).trans_eq
  rw [phaseLinear_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,div_eq_inv_mul]

theorem horizontal_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |horizontal R d k|≤latticeFrequency k*(‖d‖/R) :=
  (cos_distance _).trans (turn_size hr d k)
theorem vertical_bound {R : ℝ} (hr : 0<R) (d : V) (k : MeanZeroMode) :
    |vertical R d k|≤latticeFrequency k*(‖d‖/R) := by
  rw [vertical,abs_neg]
  exact Real.abs_sin_le_abs.trans (turn_size hr d k)

end UV.SlabPhoton.Harmonics

import UV.CriticalWilsonSolenoidal
import UV.CriticalWilsonNorm
import UV.CriticalWilsonBackground

/-! In the transverse Maxwell spectral convention the exact logarithmic density is the inverse covariance pairing minus half the Dirichlet norm. The smooth construction uses actual period-cell coefficients, with the constant mode removed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}
variable {D}
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)

variable (D)
def physical (h g:I→Test D) (c:I→ℂ) (d:∀ i x,(h i).div x=0):Input D I:=
  ⟨fun i=>(h i).spectrum,fun i=>(g i).spectrum,c,fun i=>(h i).rapid,fun i=>(g i).rapid,
    fun i=>(h i).divergence_free (d i)⟩

variable {D}

def cost (D:ChordFrame) (Y:Data):=∑' k:MeanZeroMode,‖D.mom k‖^2*‖Y k‖^2
def score (D:ChordFrame) (Y:Data) (X:Sample):=
  ∑' k:MeanZeroMode,‖D.mom k‖^2*⟪Y k,boundary D k (sample X)⟫

theorem Rapid.cost_eq (h:Rapid D Y):
    HasSum (fun k:MeanZeroMode=>‖D.mom k‖^2*‖Y k‖^2) (2*shiftNorm (lift D Y)):=by
  convert h.energy_sum.mul_left 2 using 1;funext k;ring

theorem Transverse.density (d:Transverse D Y) (h:Rapid D Y):
    (μ).map (fun X=>X+lift D Y)=(μ).withDensity
      (fun X=>ENNReal.ofReal (exp (score D Y X-cost D Y/2))):=by
  rw [h.lift_ok.translate]
  have e (X:Sample):score D Y X=2*linear (lift D Y) X:=by
    rw [d.lift_current,←(h.dual_ok.read_current X).tsum_eq,←tsum_mul_left]
    apply tsum_congr
    intro k
    rw [dual,real_inner_smul_left];ring
  have c:cost D Y=2*shiftNorm (lift D Y):=h.cost_eq.tsum_eq
  simp only [e,c,shiftDensity,mul_div_cancel_left₀ _ (two_ne_zero: (2:ℝ)≠0)]

namespace Input
variable (P:Input D I)
theorem background_rapid (b:E):Rapid D (P.background b):=by
  intro n
  choose C c u using fun i=>P.sr i n
  refine ⟨∑ i,|b i| * C i,Finset.sum_nonneg (fun i _=>mul_nonneg (abs_nonneg _) (c i)),?_⟩
  intro k j
  have e:P.background b k j=∑ i,b i*P.shift i k j:=by
    rw [←axis_val j (P.background b k),background,inner_sum]
    simp only [inner_smul_right,axis_val]
  rw [e,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u i k j) (abs_nonneg _)

theorem cameron (b:E):
    (μ).map (fun X=>X+P.family.move b)=(μ).withDensity
      (fun X=>ENNReal.ofReal (exp (score D (P.background b) X-cost D (P.background b)/2))):=by
  rw [P.moved];exact (P.related b).density (P.background_rapid b)
end Input

end Modes
end UV.CriticalWilson

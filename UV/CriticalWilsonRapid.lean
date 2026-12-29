import UV.CriticalWilsonSmoothTest

/-! Physical Fourier data obey the Gaussian cut-off estimates for every reciprocal-momentum power, including the extra power used to undo the free Maxwell amplitude in a deterministic translation. -/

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
open private frequency_ge_one from UV.HeatLinkMaxwellModes
abbrev Data := MeanZeroMode→V
def Rapid (Y:Data):Prop:=
  ∀ n:ℕ,∃ C:ℝ,0≤C ∧ ∀ (k:MeanZeroMode) (i:Fin 4),‖D.mom k‖^n*|Y k i|≤C*rawRegularization k
def Transverse (Y:Data):Prop:=∀ k:MeanZeroMode,⟪D.mom k,Y k⟫=0


theorem cell_comparison (k:MeanZeroMode):
    (1+latticeFrequency k ^2)^3≤(8/D.gap^6)*‖D.mom k‖^6:=by
  have p:=frequency_ge_one k
  have d:=D.gap_pos
  calc
    _ ≤ (2*latticeFrequency k ^2)^3:=pow_le_pow_left₀ (by positivity)
      (by linarith [one_le_pow₀ p (n:=2)]) _
    _ = (8/D.gap^6)*(D.gap*latticeFrequency k)^6:=by field_simp;ring
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg d.le (zero_le_one.trans p)) (D.lower k) _) (by positivity)

theorem Test.rapid (f:Test D):Rapid D f.spectrum:=by
  intro n
  choose M m h using fun i=>f.component_decay i (n+6)
  have d:=D.gap_pos
  refine ⟨8/D.gap^6*∑ i,M i,mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _=>m i)),?_⟩
  intro k i
  rw [rawRegularization,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (cell_comparison D k) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ((h i k).trans (Finset.single_le_sum (f:=M)
    (fun j _=>m j) (Finset.mem_univ i))) (show (0:ℝ)≤8/D.gap^6 by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem finite_rapid (f:Data) {S:Finset MeanZeroMode} (a:∀ k,k∉S→f k=0):
    Rapid D f:=by
  intro n
  let g (k:MeanZeroMode):=‖D.mom k‖^n*‖f k‖*(1+latticeFrequency k ^2)^3
  have p (k):0≤g k:=by unfold g;positivity
  refine ⟨∑ k∈S,g k,Finset.sum_nonneg (fun i _=>p i),fun k i=>?_⟩
  rw [rawRegularization,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases u:k∈S
  · apply le_trans _ (Finset.single_le_sum (f:=g) (fun j _=>p j) u)
    rw [←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i)
      (by positivity)) (by positivity)
  rw [a k u]
  simp only [PiLp.zero_apply,abs_zero,mul_zero,zero_mul]
  exact Finset.sum_nonneg fun j _=>p j

end Modes
end UV.CriticalWilson

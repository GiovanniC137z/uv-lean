import UV.CriticalWilsonReciprocalDecay
import UV.CriticalWilsonCharacters

/-! Real standing-wave coefficients of an arbitrary smooth test on a locked flat cell. The cell mean normalization preserves the real cosine and sine quadratures of the Maxwell law. -/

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
local notation "λD" => HeatLinkMarks.cellVolume D.basis

structure Test where
  field:V→V
  smooth:ContDiff ℝ ∞ field
  periodic:LatticePeriodic D.basis field

namespace Test
variable {D} (f:Test D)
def component (i:Fin 4) (x:V):ℂ:=f.field x i
def spectrum (k:MeanZeroMode):V:=WithLp.toLp 2 fun i:Fin 4=>
  (cellSize D.basis)⁻¹ * ∫ x,wave k ⟪D.mom k,x⟫*f.field x i ∂λD

theorem smooth_component (i:Fin 4):Smooth D (f.component i):=by
  refine ⟨Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp f.smooth),fun w x=>?_⟩
  rw [component,component,f.periodic w]

theorem standing (i:Fin 4) (k:MeanZeroMode):
    (f.spectrum k i:ℂ)=((cellSize D.basis)⁻¹:ℝ)*
      (quadrature k true*coeff D (f.component i) k+
       quadrature k false*coeff D (f.component i) (reflectMode k)):=by
  have p (l:MeanZeroMode) (c:ℂ):Integrable
      (fun x=>c*(phase (D.mom l) x*f.component i x)) (HeatLinkMarks.cellVolume D.basis):=by
    simpa only [add_zero] using ((f.smooth_component i).finite 0 l).const_mul c
  change (((cellSize D.basis)⁻¹ * ∫ x,wave k ⟪D.mom k,x⟫*f.field x i ∂λD:ℝ):ℂ)=_
  rw [Complex.ofReal_mul,←integral_complex_ofReal,coeff,coeff]
  congr 1
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (p k (quadrature k true)) (p (reflectMode k) (quadrature k false))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.ofReal_mul,Chords.character,component]
  ring

theorem component_decay (i:Fin 4) (n:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ k:MeanZeroMode,‖D.mom k‖^n*|f.spectrum k i|≤C:=by
  obtain ⟨C,c,b⟩:=(f.smooth_component i).decay n
  have g:=cellSize_pos D.basis
  refine ⟨(cellSize D.basis)⁻¹*(C+C),by positivity,fun k=>?_⟩
  have u:=b (reflectMode k)
  rw [mom_neg,norm_neg] at u
  rw [←Real.norm_eq_abs,←Complex.norm_real,f.standing,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr g).le,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr g).le
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  rw [mul_add,norm_mul,norm_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (quadrature_norm_le k true))
      (by positivity)).trans (b k))
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (quadrature_norm_le k false))
      (by positivity)).trans u)

end Test

end Modes
end UV.CriticalWilson

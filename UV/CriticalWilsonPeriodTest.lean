import UV.CriticalWilsonTranslation

/-! Translation of a smooth periodic test through a positive Fourier character. Differentiation is on the physical period cell, using the original orthonormal sector frame. -/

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
open private wave_add from UV.RelativeChordFourierCell

structure Smooth (f:V→ℂ):Prop where
  cd:ContDiff ℝ ∞ f
  per:∀ w:NormalReciprocalLattice D.basis,∀ x,f ((w:V)+x)=f x

def coeff (f:V→ℂ) (k:TorusMode):=∫ x,phase (D.mom k) x*f x ∂λD

def direction (f:V→ℂ) (u x:V):=fderiv ℝ f x u

namespace Smooth
variable {D} {f:V→ℂ} (h:Smooth D f)
include h

theorem sup:∃ M:ℝ,0≤M ∧ ∀ x,‖f x‖≤M:=by
  obtain ⟨C,b⟩:=(ZSpan.fundamentalDomain_isBounded D.basis).isCompact_closure.exists_bound_of_continuousOn
    h.cd.continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,fun x=>?_⟩
  have m:=b _ (subset_closure (ZSpan.fract_mem_fundamentalDomain D.basis x))
  have e:=h.per (ZSpan.floor D.basis x) (ZSpan.fract D.basis x)
  rw [ZSpan.fract_apply,add_sub_cancel] at e
  rw [e]
  rw [ZSpan.fract_apply] at m
  exact m.trans (le_abs_self _)

theorem dir (u:V):Smooth D (direction f u):=by
  refine ⟨(h.cd.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const,fun w x=>?_⟩
  unfold direction
  rw [←fderiv_comp_add_left]
  simp_rw [h.per w]

theorem moved (a:V) (k:TorusMode):
    (∫ x,phase (D.mom k) x*f (x+a) ∂λD)=phase (D.mom k) (-a)*coeff D f k:=by
  have m:=periodic_cell_translate D.basis (fun x=>phase (D.mom k) x*f x)
    (fun w x=>by dsimp only; rw [wave_add,D.character k,one_mul,h.per w]) a
  rw [coeff,←m,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [←mul_assoc,←wave_add,show -a+(x+a)=x by abel]

theorem finite (a:V) (k:TorusMode):
    Integrable (fun x=>phase (D.mom k) x*f (x+a)) (HeatLinkMarks.cellVolume D.basis):=by
  obtain ⟨M,_,b⟩:=h.sup
  have p:Continuous (phase (D.mom k)):=by unfold phase;fun_prop
  have j:Continuous (fun x=>phase (D.mom k) x*f (x+a)):=
    p.mul (h.cd.continuous.comp (continuous_id'.add (continuous_const (y:=a))))
  refine (integrable_const M).mono' j.aestronglyMeasurable (.of_forall fun x=>?_)
  rw [norm_mul,phase_norm,one_mul]
  exact b _
end Smooth

end Modes
end UV.CriticalWilson

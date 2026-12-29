import UV.CriticalWilsonInterpolate
import UV.CriticalWilsonPhase

/-! Period reduction preserves the actual differentiated chord, including the variation of the field along its entire lift. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.RelativeSoft.Chord
variable {A:V→V} {W R σ:ℝ}
variable {C:ℝ} {L:ℕ}

def contains (D:ChordFrame) (C:ℝ):Prop:=∀ x:V,‖ZSpan.fract D.basis x‖≤C

theorem exists_ball:∃ C:ℝ,1≤C ∧ contains D C:=by
  obtain ⟨a,b⟩:=(ZSpan.fundamentalDomain_isBounded D.basis).isCompact_closure.exists_bound_of_continuousOn
      (continuous_id' (X:=V)).continuousOn
  exact ⟨max 1 a,le_max_left ..,fun x=>(b _ (subset_closure
    (ZSpan.fract_mem_fundamentalDomain D.basis x))).trans (le_max_right ..)⟩

variable {D:ChordFrame} (p:Interpolate C L r σ W A) (h:contains D C) (hp:LatticePeriodic D.basis A)
include p h hp in
theorem all_points (x:V):‖A x‖≤4*W/r:=by
  have e:=hp (ZSpan.floor D.basis x) (ZSpan.fract D.basis x)
  rw [ZSpan.fract_apply,add_sub_cancel] at e
  rw [e]
  exact p.field_bound _ (h x)

include hp in
theorem periodic_derivative (ha:ContDiff ℝ ∞ A) (w:NormalReciprocalLattice D.basis) (x:V):
    fderiv ℝ A ((w:V)+x) = fderiv ℝ A x:=by
  have a:= (ha.differentiable (by simp) ((w:V)+x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_add (w:V))
  have e:A ∘ (HAdd.hAdd (w:V))=A:=by funext y; exact hp w y
  rw [e] at a
  simpa using a.fderiv.symm

include p hp h in
theorem all_bends (x z:V) (j t:Fin 4):
    ‖z‖*|bend A x z (osAxis t) j|≤9*W*(1/r+√(σ/r^3))*grow σ z:=by
  have e (w:NormalReciprocalLattice D.basis) (y:V):
      bend A ((w:V)+y) z (osAxis t) j=bend A y z (osAxis t) j:=by
    simp only [bend,add_assoc,periodic_derivative hp p.coarse.smooth]
  have f:=e (ZSpan.floor D.basis x) (ZSpan.fract D.basis x)
  rw [ZSpan.fract_apply,add_sub_cancel] at f
  rw [f]
  exact p.bend_bound _ _ (h x) _ _


end UV.CriticalWilson

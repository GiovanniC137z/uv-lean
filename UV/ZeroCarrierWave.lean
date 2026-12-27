import UV.ZeroPhysicalShell

/-! The four separated trigonometric probes. The sign conventions
use the positive first active component for a cosine and the opposite
label for its sine, as in the original real Maxwell basis. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

variable {D} (C : CarrierCircle D) (n : ℕ) (sine b : Bool)

def orientation : MeanZeroMode :=
  ⟨if sine then -side C n b else side C n b, by
    have h : side C n b ≠ 0 := fun he =>
      (side_positive C n b).ne' (congrFun he 0)
    split
    · exact neg_ne_zero.mpr h
    · exact h⟩

theorem orientation_norm :
    ‖D.mom (orientation C n sine b)‖ = sqrt (sampleSq C n + spatialSq C) := by
  rw [←side_sq C n b,sqrt_sq (norm_nonneg _)]
  cases sine
  · rfl
  · change ‖D.mom (-side C n b)‖ = _
    rw [show -side C n b = 0-side C n b by simp,D.sub,D.zero,zero_sub,norm_neg]

theorem orientation_orth : ⟪D.mom (orientation C n sine b),C.u.val⟫ = 0 := by
  cases sine
  · exact side_orth C n b
  · change ⟪D.mom (-side C n b),C.u.val⟫ = 0
    rw [show -side C n b = 0-side C n b by simp,D.sub,D.zero,zero_sub,inner_neg_left,
      side_orth,neg_zero]

theorem orientation_ne : orientation C n sine true ≠ orientation C n sine false := by
  intro he
  have h : carrier C n + C.p = carrier C n - C.p := by
    have hv := congrArg Subtype.val he
    cases sine <;> simpa only [orientation,side,if_true,Bool.false_eq_true,if_false,neg_inj]
      using hv
  apply C.spatial
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply] at hi
  change C.p i = 0
  omega

theorem active_zero (k : MeanZeroMode) (hk : k.val 0 ≠ 0) : firstActive k = 0 :=
  le_antisymm (Finset.min'_le (Finset.univ.filter (fun i => k.val i ≠ 0)) 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
    (Fin.zero_le _)

theorem orientation_value (x : V) :
    modeOnCover (orientation C n sine b) (pull D x) =
      sqrt 2 * (if sine then sin ⟪D.mom (side C n b),x⟫ else cos ⟪D.mom (side C n b),x⟫) := by
  have h := side_positive C n b
  have h0 : (orientation C n sine b).val 0 ≠ 0 := by
    cases sine <;> simp [orientation,h.ne']
  rw [modeOnCover,active_zero _ h0]
  cases sine
  · simp [orientation,h,phase]
  · simp [orientation,not_lt.mpr h.le,phase]

def separated (temporalSine spatialSine : Bool) : Standing D (sqrt (sampleSq C n + spatialSq C)) where
  k := orientation C n (xor temporalSine spatialSine) true
  l := orientation C n (xor temporalSine spatialSine) false
  u := C.u
  v := C.u
  left := orientation_norm C n _ _
  right := orientation_norm C n _ _
  transverse := orientation_orth C n _ _
  orthogonal := orientation_orth C n _ _
  c := (if temporalSine && spatialSine then -1 else 1) * (sqrt 2 / 2)
  d := (if (!temporalSine) && spatialSine then -1 else 1) * (sqrt 2 / 2)
  unit := by
    have hp := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    cases temporalSine <;> cases spatialSine <;> norm_num <;> nlinarith
  split := Or.inr (orientation_ne C n _)

end UV.RelativeSoft.FlatPhoton
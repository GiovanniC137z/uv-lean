import UV.ZeroCarrierWave

/-! Check the trigonometric identity on the actual cover.
The two separable unit waves multiply to the normalized real
two-mode probe, including the sign for the sine product. -/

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


def trig (sine : Bool) (x : ℝ) := if sine then sin x else cos x

variable {D} (C : CarrierCircle D) (n : ℕ)

theorem carrier_shape (b d : Bool) (x : V) :
    let F := separated C n b d
    F.c * modeOnCover F.k (pull D x) + F.d * modeOnCover F.l (pull D x) =
      (sqrt 2 * trig b ⟪D.mom (carrier C n),x⟫) *
      (sqrt 2 * trig d ⟪D.mom C.p,x⟫) := by
  have he (s t : Bool) :
      modeOnCover (orientation C n s t) (pull D x) =
        sqrt 2 * trig s (⟪D.mom (carrier C n),x⟫ +
          if t then ⟪D.mom C.p,x⟫ else -⟪D.mom C.p,x⟫) := by
    rw [orientation_value]
    cases t <;> simp [side,trig,momentum_add,D.sub,inner_add_left,inner_sub_left,←sub_eq_add_neg]
  dsimp only [separated]
  rw [he,he]
  cases b <;> cases d <;> simp [trig,sin_add,cos_add] <;> ring

end UV.RelativeSoft.FlatPhoton
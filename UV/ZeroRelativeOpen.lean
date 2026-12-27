import UV.ZeroRelativeInverse

/-! The full open operator on the domain of the free Dirac
symbol. Written with the relative factor on the right of R₀,
the inverse keeps the physical order of the spin factors. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℝ} (hm : 0 < m) {R Y : H →L[ℂ] H} (hR : MassIdentity m R) (hY : skewReal Y)

def openLine (R Y : H →L[ℂ] H) := R * Ring.inverse (relativeMap R Y)

include hm hR hY

theorem relative_right (x : H) :
    relativeMap R Y (Ring.inverse (relativeMap R Y) x) = x := by
  change (relativeMap R Y * Ring.inverse (relativeMap R Y)) x = _
  rw [Ring.mul_inverse_cancel _ (relative_unit hm hR hY)]
  rfl

theorem line_mass : MassIdentity m (openLine R Y) := by
  intro x
  have h := relative_mass hR hY (Ring.inverse (relativeMap R Y) x)
  rw [relative_right hm hR hY] at h
  exact h

theorem line_bound (x : H) : ‖openLine R Y x‖ ≤ ‖x‖ / m :=
  mass_estimate (line_mass hm hR hY x) hm

theorem line_left (x : H) : openLine R Y (x+Y (R x)) = R x := by
  change (openLine R Y * relativeMap R Y) x = _
  rw [openLine,mul_assoc,Ring.inverse_mul_cancel _ (relative_unit hm hR hY),mul_one]

theorem line_right (x : H) : openLine R Y x = R (x - Y (openLine R Y x)) := by
  have h : Ring.inverse (relativeMap R Y) x + Y (openLine R Y x) = x :=
    relative_right hm hR hY x
  exact congrArg R (eq_sub_of_add_eq h)

theorem line_resolvent (x : H) :
    openLine R Y x - R x = -openLine R Y (Y (R x)) := by
  have h := line_left hm hR hY x
  rw [map_add] at h
  rw [eq_sub_of_add_eq h]
  abel

theorem line_gap (x : H) : ‖openLine R Y x - R x‖ ≤ ‖Y (R x)‖ / m := by
  rw [line_resolvent hm hR hY,norm_neg]
  exact line_bound hm hR hY _

theorem line_equal_iff (inj : Function.Injective R) (x : H) :
    openLine R Y x = R x ↔ Y (R x) = 0 := by
  constructor
  · intro he
    have h := line_right hm hR hY x
    rw [he] at h
    exact (sub_eq_self.mp (inj h).symm)
  · intro he
    have h := line_left hm hR hY x
    rwa [he,add_zero] at h

end UV.RelativeSpectrum
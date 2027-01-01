import UV.SectorPlaneNormalCoarea
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The two localizations of the ambient scalar action. In the orthonormal
velocity chart write (u,w) for the axial and transverse coordinates. The GT
carrier, its affine offset, the independent shell branch and the complete
copy measure are retained. No restriction on loop momentum is imposed. -/
noncomputable section
namespace UV.EditionCoarea
open MeasureTheory Set Real UV.SectorPlane
open scoped Pointwise InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V]

def height (R : ℝ) (w : V) := √(R^2-‖w‖^2)

/-- The regular axial delta on the two roots, before the oriented flux.
The rim is not a regular root and is excluded in this chart. -/
def axialDelta (R : ℝ) (w : V) (F : ℝ → ℝ) :=
  F (height R w) / |2 * height R w| + F (-height R w) / |2 * -height R w|

def flux (ε : Evolution) (u : ℝ) := 2 * max (evolutionSign ε * u) 0

theorem regular {R : ℝ} {w : V} (hw : w ∈ Metric.ball 0 R) (u : ℝ) :
    0 < height R w ∧
    (u^2 + ‖w‖^2 = R^2 ↔ u = height R w ∨ u = -height R w) ∧
    HasDerivAt (fun a : ℝ => a^2 + ‖w‖^2 - R^2) (2*u) u := by
  have h := mem_ball_zero_iff.mp hw
  have hp : 0 < R^2-‖w‖^2 := by nlinarith [norm_nonneg w]
  refine ⟨sqrt_pos_of_pos hp, ?_, ?_⟩
  · rw [← sq_eq_sq_iff_eq_or_eq_neg, height, sq_sqrt hp.le]
    constructor <;> intro e <;> linarith
  · simpa using (((hasDerivAt_pow 2 u).add_const (‖w‖^2)).sub_const (R^2))

theorem axial_cancel (ε : Evolution) {R : ℝ} {w : V} (hw : w ∈ Metric.ball 0 R)
    (F : ℝ → ℝ) :
    axialDelta R w (fun u => flux ε u * F u) = F (evolutionSign ε * height R w) := by
  have hp := (regular hw 0).1
  have h2 : 0 < 2 * height R w := by positivity
  cases ε <;> simp [axialDelta, flux, evolutionSign, max_eq_left hp.le,
    max_eq_right (neg_nonpos.mpr hp.le), abs_of_pos h2] <;> field_simp

variable [InnerProductSpace ℝ V]

/-- In the orthogonal frame the second coordinate is transverse and the
first multiplies the fixed unit axis eΓ. -/
def shellPoint (R : ℝ) (ε : Evolution) (y : V) :=
  (R * (evolutionSign ε * √(1-‖y‖^2)), R • y)

theorem shell_spec (ε : Evolution) {R : ℝ} (hr : 0<R) {y : V} (hy : y ∈ Metric.ball 0 1) :
    (shellPoint R ε y).1^2 + ‖(shellPoint R ε y).2‖^2 = R^2 ∧
    0 < evolutionSign ε * (shellPoint R ε y).1 := by
  have hp : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y, mem_ball_zero_iff.mp hy]
  simp only [shellPoint, mul_pow, norm_smul, Real.norm_eq_abs, sq_abs, evolutionSign_sq,
    sq_sqrt hp.le]
  constructor
  · ring
  · rw [mul_left_comm, ← mul_assoc (evolutionSign ε), ← sq, evolutionSign_sq]
    positivity

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def rawShell (R : ℝ) (ε : Evolution) (F : ℝ × V → ℝ) :=
  (∫ w in Metric.ball (0:V) R, axialDelta R w (fun u => flux ε u * F (u,w))) /
    volume.real (Metric.ball (0:V) R)

theorem normalized (ε : Evolution) {R : ℝ} (hr : 0<R) (F : ℝ × V → ℝ) :
    rawShell R ε F = (∫ y in Metric.ball (0:V) 1, F (shellPoint R ε y)) /
      volume.real (Metric.ball (0:V) 1) := by
  let g := fun w : V => F (evolutionSign ε * height R w, w)
  have e : (∫ w in Metric.ball (0:V) R, axialDelta R w (fun u => flux ε u * F (u,w))) =
      ∫ w in Metric.ball (0:V) R, g w :=
    setIntegral_congr_fun measurableSet_ball (fun w hw => axial_cancel ε hw (fun u => F (u,w)))
  have h (y : V) : g (R • y) = F (shellPoint R ε y) := by
    dsimp [g,height,shellPoint]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    congr 2
    rw [show R^2-(R^2*‖y‖^2)=R^2*(1-‖y‖^2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hr.le]
    ring
  have scale := Measure.setIntegral_comp_smul_of_pos volume g (Metric.ball 0 1) hr
  simp_rw [h, smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one, smul_eq_mul] at scale
  rw [rawShell,e,scale,measureReal_def,Measure.addHaar_ball_of_pos volume _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {I : Type*} [MeasurableSpace I]

/-- Scalar action on all fixed regular charts with the declared copy law.
The real argument t is the uncentered arclength along the unit GT carrier.
The transverse delta is a Dirac measure in its orthogonal complement.
The input F includes the same normal-history integral on both sides. -/
theorem monomial (μ : Measure I) (plane : I → Plane E) (ε : I → Evolution)
    {R : ℝ} (hr : 0<R) (N : ℝ) (F : I → E → Spatial → ℝ × V → ℝ) :
    N * (∫ i, ∫ t : ℝ,
      ∫ z : (ℝ ∙ (plane i).Ghat.val)ᗮ,
        ∫ x : Spatial, rawShell R (ε i) (F i (t • (plane i).Ghat.val + z.val) x)
          ∂volume ∂Measure.dirac 0 ∂volume ∂μ) =
      N * (∫ i, ∫ G₀ : ℝ, ∫ x : Spatial,
        (∫ y in Metric.ball (0:V) 1, F i ((plane i).embedGTL G₀ x).1 x
          (shellPoint R (ε i) y)) / volume.real (Metric.ball (0:V) 1) ∂volume ∂volume ∂μ) := by
  congr 1
  apply integral_congr_ae
  filter_upwards with i
  simp only [integral_dirac,Submodule.coe_zero,add_zero,normalized _ hr,Plane.embedGTL]
  exact (integral_add_right_eq_self (μ := volume) (fun t => ∫ x : Spatial,
    (∫ y in Metric.ball (0:V) 1, F i (t • (plane i).Ghat.val) x (shellPoint R (ε i) y)) /
      volume.real (Metric.ball (0:V) 1)) (plane i).b_s).symm

end UV.EditionCoarea

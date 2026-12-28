import UV.PairDiracRepairLight

/-! Every Wick pair may have two matter ends, one smooth photon test, or two photon tests. The proof works on the entire Fourier L² test space. The time variable of a Coulomb line is never identified with any other line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Probe where
  val : Photon → ℂ
  meas : Measurable val
  finite : Integrable (fun q => ‖val q‖^2) photonLaw

variable (M : Model) (b : Kind) (a : ℝ)

def face : Option Probe → Photon → ℝ
  | none => matter M b a
  | some _ => fun _ => 1

def testValue : Option Probe → Photon → ℂ
  | none => fun _ => 1
  | some f => f.val

def side (f : Option Probe) (q : Photon) := face M b a f q * ‖testValue f q‖

theorem face_nonneg (f : Option Probe) (q : Photon) : 0≤face M b a f q := by
  cases f
  · exact (end_pos ..).le
  · exact zero_le_one

theorem test_meas (f : Option Probe) : Measurable (testValue f) := by
  cases f with
  | none => exact measurable_const
  | some f => exact f.meas

theorem side_meas (f : Option Probe) : Measurable (side M b a f) := by
  have hm : Measurable (face M b a f) := by
    cases f
    · exact matter_meas M b a
    · exact measurable_const
  exact hm.mul (test_meas f).norm

theorem side_nonneg (f : Option Probe) (q : Photon) : 0≤side M b a f q :=
  mul_nonneg (face_nonneg _ _ _ _ _) (norm_nonneg _)

theorem side_square {a : ℝ} (ha : 0<a) (f : Option Probe) :
    Integrable (fun q => cov M b q * side M b a f q ^ 2) photonLaw := by
  cases f with
  | none =>
    simpa only [side,face,testValue,norm_one,mul_one] using line_finite M b ha
  | some f =>
    obtain ⟨B,_,hB⟩ := cov_bounded M b
    simp only [side,face,testValue,one_mul]
    apply (f.finite.const_mul B).mono'
      ((cov_meas M b).mul (f.meas.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_of_nonneg (mul_nonneg (cov_nonneg M b q) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hB q) (sq_nonneg _)

structure Line where
  kind : Kind
  left : Option Probe
  right : Option Probe

namespace Line
variable (l : Line)
def pay (q : Photon) := face M l.kind a l.left q * face M l.kind a l.right q
def value (q : Photon) := (cov M l.kind q:ℂ)*testValue l.left q*testValue l.right q

theorem value_meas : Measurable (l.value M) :=
  ((Complex.continuous_ofReal.measurable.comp (cov_meas M l.kind)).mul
    (test_meas l.left)).mul (test_meas l.right)

theorem finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => ‖l.value M q‖ * l.pay M a q) photonLaw := by
  let u := side M l.kind a l.left
  let v := side M l.kind a l.right
  have he (q : Photon) : ‖l.value M q‖ * l.pay M a q = cov M l.kind q * (u q*v q) := by
    rw [value,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cov_nonneg _ _ _)]
    unfold u v side pay
    ring
  simp_rw [he]
  refine ((side_square M l.kind ha l.left).add
      (side_square M l.kind ha l.right)).mono'
    ((cov_meas M l.kind).mul ((side_meas _ _ _ _).mul
      (side_meas _ _ _ _))).aestronglyMeasurable ?_
  filter_upwards with q
  change ‖cov M l.kind q * (u q*v q)‖ ≤ cov M l.kind q*u q^2 + cov M l.kind q*v q^2
  rw [Real.norm_of_nonneg (mul_nonneg (cov_nonneg _ _ _)
    (mul_nonneg (side_nonneg _ _ _ _ _) (side_nonneg _ _ _ _ _))),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (cov_nonneg _ _ _)
  nlinarith [sq_nonneg (u q-v q),sq_nonneg (u q),sq_nonneg (v q)]
end Line

end UV.FixedShell

import UV.CriticalWilsonMixedNormDomination
import UV.CriticalWilsonMarks

/-! A single marked envelope dominates the charge derivatives on every lift simultaneously at all real charges. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
open UV.RelativeSoft.Chord UV.CellSpectrum
variable (k : ℕ) (e m : ℝ) (X : Sample) (x z : V) (i j : Fin 4)

def marks (D : ChordFrame) (s r σ : ℝ) (k : ℕ) (X : Sample) (x z : V) :=
  ENNReal.ofReal (price (k+1)*σ^k*shell σ z)*(ray D s r X x z)^k

include hr in
theorem marks_meas :
    Measurable fun a : Sample × V × V => marks D s r σ k a.1 a.2.1 a.2.2 := by
  have co : Continuous (fun z => shell σ z) := by
    simp only [shell,density_eq]
    fun_prop
  exact (measurable_const.mul (co.measurable.comp
    (measurable_snd.comp measurable_snd))).ennreal_ofReal.mul
    ((ray_meas D hr s measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).pow_const k)

include hs in
theorem lift_size :
    ‖z‖^k * ‖spinKernel σ z i j‖ ≤ price (k+1)*σ^k*shell σ z := by
  have h : ‖spinKernel σ z i j‖ ≤ liftSize σ z := by
    rw [←spinHS_norm hs]
    exact PiLp.norm_apply_le (spinHS σ z) (i,j)
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) k)).trans
  have v := widen hs (v:=z) (z:=z) (by simpa using hs.le) (k+1)
  rw [liftSize]
  field_simp
  convert v using 1
  ring

include hs in
theorem marked_le :
    ‖marked k σ e (field D s r X) x z i j‖ₑ ≤ marks D s r σ k X x z := by
  have jn : ‖z‖ₑ^k * ‖spinKernel σ z i j‖ₑ ≤ ENNReal.ofReal (price (k+1)*σ^k*shell σ z) := by
    simp only [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),
      ←ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (lift_size hs k z i j)
  have eq : ‖phaseMark k e (-line (field D s r X) x z)‖ₑ =
      ‖line (field D s r X) x z‖ₑ^k := by
    rw [←ofReal_norm_eq_enorm,phase_mark_norm,abs_neg,ENNReal.ofReal_pow (abs_nonneg _),
      Real.enorm_eq_ofReal_abs]
  rw [phase_marks,enorm_mul,eq]
  apply (mul_le_mul_right' (pow_le_pow_left' (line_bound D s X x z) k) _).trans
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_right' jn _

include hs in
theorem dominate (hr : 0<r) (a b : SpinPoint) :
    ‖(UV.BoundedHop.kernel D.basis hs (baseField D hr s X) k e).val a b‖ₑ ≤
      spread D (marks D s r σ k) X a.1 b.1 := by
  apply enorm_tsum_le_tsum_enorm.trans
  exact ENNReal.tsum_le_tsum (fun w => marked_le D (r:=r) hs s k e X a.1 ((w:V)+(b.1-a.1)) a.2 b.2)


end UV.CriticalWilson.MixedNorm

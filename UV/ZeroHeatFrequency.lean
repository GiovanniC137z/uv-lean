import UV.ZeroHeatIdentity

/-! The same bounded physical probe works at every frequency.
At fixed positive width the two harmonic factors dominate every
power of the carrier. The first moment is subtracted at real charge. -/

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

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

open UV.CellSpectrum UV.PhysicalShift UV.HeatLinkDeterminant

variable {D} {q : ℝ} (F : Standing D q) {r a m : ℝ} (hr : 0 < r) (ha : 0 < a)
  (hm : 0 < m) (s e : ℝ)

def heatMeasured (m : ℝ) := (heatRead F hr ha s e m).re

def meanCap (D : ChordFrame) (m : ℝ) :=
  |probeCost D.basis ha m 4 2| + (probeCost D.basis ha m 4 1)^2

theorem meanCap_nonneg (D : ChordFrame) (m : ℝ) :
    0 ≤ meanCap ha D m := add_nonneg (abs_nonneg _) (sq_nonneg _)

include hm

theorem connected_estimate :
    ‖connected (shiftedPartition F hr ha s e m)‖ ≤ meanCap ha D m := by
  have h (n : ℕ) : ‖iteratedDeriv n (shiftedPartition F hr ha s e m) 0 /
      shiftedPartition F hr ha s e m 0‖ ≤ probeCost D.basis ha m 4 n := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (heat_lower F hr ha hm s e)).trans
      ((partition_smooth F hr ha s e m).2 n 0)
  unfold connected
  refine (norm_sub_le _ _).trans (add_le_add ((h 2).trans (le_abs_self _)) ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h 1) 2

theorem heat_defect :
    heatMeasured F hr ha s e m - (q^2)⁻¹ =
      e^2 * (fieldResponse q r s)^2 * (connected (shiftedPartition F hr ha s e m)).re := by
  rw [heatMeasured,heat_covariance F hr ha hm s e,Complex.add_re,Complex.ofReal_re,
    add_sub_cancel_left,←Complex.ofReal_pow,Complex.re_ofReal_mul,mul_pow]

variable (D)

theorem heat_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ F : Standing D q,
      q^n * |heatMeasured F hr ha s e m - (q^2)⁻¹| ≤ C := by
  have hc := meanCap_nonneg ha D m
  refine ⟨(e^2*s^2)*((n.factorial:ℝ)/(2*r)^n)*meanCap ha D m, by positivity,?_⟩
  intro q hq F
  have hz := zero_le_one.trans hq
  have hE : exp (-r*q)^2 = exp (-(2*r*q)) := by
    rw [sq,←exp_add]
    congr 1
    ring
  have hb := UV.pow_mul_exp_neg_le (by positivity : 0 < 2*r) hz n
  have ht : ((q^2)⁻¹)^2 ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hq))
  have hw := (Complex.abs_re_le_norm _).trans (connected_estimate F hr ha hm s e)
  rw [heat_defect F hr ha hm s e,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ e^2*(fieldResponse q r s)^2),fieldResponse,responseStep,mul_pow,mul_pow,hE]
  calc
    _ = (e^2*s^2)*(q^n*exp (-(2*r*q))) * (((q^2)⁻¹)^2 *
          |(connected (shiftedPartition F hr ha s e m)).re|) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
      ((mul_le_of_le_one_left (abs_nonneg _) ht).trans hw) (by positivity) (by positivity)

end UV.RelativeSoft.FlatPhoton
import UV.HeatBulkMagneticRelative

/-! Second-order expansion with a quantitative error. The spatial remainder is bounded by the square of the outer squared radius divided by squared frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)

theorem estimate {y z m w d a:ℝ} (p:0<y) (t:0≤z) (s:z≤m) (h:0≤w) (c:0≤d)
    (b:|a-w/(y+z)|≤d*(w/(y+z))):
    |y^2*a-y*w+z*w|≤(m^2/y+y*d)*w:=by
  have u:0<y+z:=by positivity
  have i:|y^2*(a-w/(y+z))|≤y*d*w:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left h p (le_add_of_nonneg_right t)) c) (sq_nonneg _)) ?_
    exact le_of_eq (by field_simp)
  have r:|z^2*w/(y+z)|≤m^2/y*w:=by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) p (le_add_of_nonneg_right t)).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ t s 2) h) p.le).trans_eq (mul_div_right_comm ..))
  have f:y^2*a-y*w+z*w=z^2*w/(y+z)+y^2*(a-w/(y+z)):=by field_simp;ring
  rw [f,add_mul]
  exact (abs_add_le ..).trans (add_le_add r i)

end Magnetic
end Volume
end UV.HeatBulk

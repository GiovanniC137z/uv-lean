import UV.HeatBulkMagneticSlice
import UV.HeatBulkMagneticRemainder

/-! After multiplying the error by x², the annular Maxwell estimate gives a decaying remainder independent of the subsequence and of the limiting state. -/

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
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace Annulus
variable (A:Annulus M)

variable {q k}
def error (x:ℝ):=(A.b+A.ε)^2/x+x*decay M x
theorem error_limit:Tendsto A.error atTop (𝓝 0):=by
  have t:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ((A.b+A.ε)^2)).add (decay_limit M)
  simpa only [mul_zero,zero_add,←div_eq_mul_inv] using t

theorem deviation (r:0<q^2) (b:M.Bounds (join q k) (K (join q k))):
    |(q^2)^2*kernel K A.g q k-q^2*A.g.weight k+‖k‖^2*A.g.weight k|
      ≤A.error (q^2)*A.g.weight k:=by
  have h:=A.relative b
  by_cases z:A.g.val k=0
  · simp only [baseline,A.empty k z,zero_div,sub_zero,mul_zero,abs_nonpos_iff] at h
    simp [h,A.empty k z]
  exact estimate r (sq_nonneg _) (A.localize k z).2.le (A.g.w_nn _) (decay_nonneg M _) h

include H in
theorem high (p:0<q^2) (l:Regular M K q):
    |(q^2)^2*signal K A.g q-q^2+A.moment|≤A.error (q^2):=by
  let f (k:S):=(q^2)^2*kernel K A.g q k-q^2*A.g.weight k+‖k‖^2*A.g.weight k
  have i:Integrable f:=(((A.slice_int H p l).const_mul _).sub
    (A.g.w_int.const_mul _)).add A.weighted_int
  have b:=(abs_integral_le_integral_abs (f:=f)).trans
    (integral_mono_ae i.abs (A.g.w_int.const_mul (A.error (q^2)))
      (l.mono fun _=>A.deviation p))
  rw [integral_const_mul,A.normalized,mul_one] at b
  unfold f at b
  have j:=(A.slice_int H p l).const_mul ((q^2)^2)
  have c:=A.g.w_int.const_mul (q^2)
  have e:Integrable (fun a=>(q^2)^2*kernel K A.g q a-q^2*A.g.weight a):=j.sub c
  rw [integral_add e A.weighted_int,integral_sub j c,integral_const_mul,
    integral_const_mul,A.normalized,mul_one] at b
  exact b
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

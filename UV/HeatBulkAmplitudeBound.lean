import UV.HeatBulkFourierVector

/-! The unsmoothed real amplitudes decay uniformly in the phase. The price is an L¹ seminorm of the restored Schwartz vector. -/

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
open scoped Classical
namespace Fourier
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000

def fee (F:Tests):=∑ i,∫ x,‖restore (F i) x‖
theorem fee_nn:0≤fee F:=Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>norm_nonneg _

theorem tone_le (f:Scalar) (x:V):‖tone p r x*f x‖≤‖f x‖:=by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs];exact abs_cos_le_one _)

theorem listen_ct (f:Scalar):Continuous (fun q=>listen q r f):=by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖f x‖)
    (.of_forall fun i=>(tone_int i r f).aestronglyMeasurable)
    (.of_forall fun i=>ae_of_all _ (tone_le i r f)) f.integrable.norm
  filter_upwards with x
  exact (show Continuous (fun i=>tone i r x*f x) by unfold tone;fun_prop).tendsto q

theorem listen_le (f:Scalar):
    ‖listen p r f‖≤Lattice.smooth p*(∫ x,‖restore f x‖):=by
  rw [←cancel p r f,norm_mul,Real.norm_eq_abs (Lattice.smooth p),abs_of_pos (Lattice.smooth_pos _)]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono (tone_int _ _ _).norm (restore f).integrable.norm (tone_le p r (restore f))))
      (Lattice.smooth_pos _).le

theorem amp_le:‖amplitude F p r‖≤Lattice.smooth p*fee F:=by
  rw [amplitude,fee,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _=>?_)
  rw [norm_smul,(osAxis _).property,mul_one]
  exact listen_le p r _

end Fourier
end Volume
end UV.HeatBulk

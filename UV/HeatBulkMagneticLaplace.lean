import UV.HeatBulkMagneticTransferMix
import UV.HeatBulkMagneticLag

/-! A finite positive mixture of carrier exponentials, even with weight at rate zero, would give exactly the forbidden frequency readings. -/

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

variable (μ:Measure ℝ) [IsFiniteMeasure μ] (s:∀ᵐ E ∂μ,0≤E)
include s in
theorem mixed_probe (a:Away u):
    (∫⁻ q,ENNReal.ofReal (u.windowWeight q)*transfer μ q)=
    ENNReal.ofReal (∫ t,u.paired.pulse t*Spectral.lap μ |t|):=by
  have t:=rate_mixture u μ s a
  let F:=fun q E:ℝ=>ENNReal.ofReal (singleWeight u E q)
  have v q:ENNReal.ofReal (u.windowWeight q)*transfer μ q=∫⁻ E,F q E ∂μ:=by
    unfold transfer
    rw [←lintegral_const_mul _ (by fun_prop)]
    simp only [F,singleWeight,ENNReal.ofReal_mul (Window.weight_nonneg q u)]
  have b:Measurable (Function.uncurry F):=by
    have l:=u.smooth.continuous.measurable
    unfold F Function.uncurry singleWeight Window.windowWeight
    fun_prop
  have p:0≤ᵐ[μ] (fun E=>∫ q,singleWeight u E q):=
    s.mono fun _ e=>integral_nonneg (fun _=>single_nn _ u e)
  simp_rw [v]
  rw [lintegral_lintegral_swap b.aemeasurable,t.2,ofReal_integral_eq_lintegral_ofReal t.1 p]
  exact lintegral_congr_ae (s.mono fun _ e=>(ofReal_integral_eq_lintegral_ofReal
    (single_int u e) (ae_of_all _ fun _=>single_nn _ u e)).symm)

namespace Annulus
variable (A:Annulus M) {D:Law} {Y:State D Tests}
include s in
theorem no_laplace (h:M.Describes Y K)
    (r:∀ t,0≤t→Spectral.lap μ t=A.lag K t):False:=by
  refine A.no_transfer Y h μ 0 ⟨s,fun v a=>?_⟩
  rw [zero_mul,zero_add,A.lag_measurement v h]
  refine (mixed_probe v μ s a).trans ?_
  have l (t:ℝ):Spectral.lap μ |t|=A.lag K t:=by
    rw [r _ (abs_nonneg _)]
    rcases le_total 0 t with b|b
    · rw [abs_of_nonneg b]
    rw [abs_of_nonpos b,A.lag_even]
  simp only [l]
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

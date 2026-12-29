import UV.HeatBulkMagneticObstruction
import UV.PhotonLimitSquared

/-! A positive carrier transfer law gives precisely the positive squared-frequency measure. A static component supported at zero is allowed independently. -/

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
open UV.MagneticObstruction
variable {ρ:Measure ℝ}

def transfer (μ:Measure ℝ) (q:ℝ):ℝ≥0∞:=
  ∫⁻ E,ENNReal.ofReal (2*E/(q^2+E^2)) ∂μ

theorem lift (μ:Measure ℝ) (s:∀ᵐ E ∂μ,0≤E):
    transform (Spectral.squared μ) (q^2)=transfer μ q:=by
  rw [transform,Spectral.squared,lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [s] with E p
  simp only [Pi.mul_apply,div_eq_mul_inv,ENNReal.ofReal_mul (mul_nonneg zero_le_two p)]

variable {D:Law} (Y:State D Tests)
def Transfer (Y:State D Tests) (g:Window S) (μ:Measure ℝ) (w:ℝ≥0∞):Prop:=
  (∀ᵐ E ∂μ,0≤E) ∧ ∀ u:Window ℝ,Away u→
    w*ENNReal.ofReal (u.val 0^2)+
    (∫⁻ q,ENNReal.ofReal (timeFactor*u.val q^2)*transfer μ q)=
    ENNReal.ofReal (measured Y u g)

theorem Transfer.represents {μ:Measure ℝ} {w:ℝ≥0∞} (l:Transfer Y g μ w):
    Represents Y g (Spectral.squared μ):=by
  refine ⟨Spectral.supported μ,fun u a=>?_⟩
  simpa only [probe,lift _ μ l.1,a.self_of_nhds,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,ENNReal.ofReal_zero,mul_zero,zero_add] using l.2 u a

namespace Annulus
variable (A:Annulus M)
theorem no_transfer (h:M.Describes Y K) (μ:Measure ℝ) (w:ℝ≥0∞):
    ¬Transfer Y A.g μ w:=fun t=>A.no_weak Y h (Transfer.represents A.g Y t)
end Annulus

end Magnetic
end Volume
end UV.HeatBulk

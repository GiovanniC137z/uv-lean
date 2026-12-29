import UV.HeatBulkComplete
import UV.ZeroKuboObserve

/-! For the unsampled boundary observable, the comparison weights are precisely the inverse Maxwell symbols divided by one plus or minus the sampled curvature price. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


def symbol (a δ:ℝ) (b:Bool) (p:V):=
  let t:=δ*exp (-a*‖p‖)^2
  (‖p‖^2)⁻¹/(if b then 1+t else 1-t)
def formPrice (R a δ:ℝ) (b:Bool) (f:Probe) (k:MeanZeroMode):=
  symbol a δ b (momentum R k)*‖f k‖^2

include hr
theorem screen_read (k:MeanZeroMode):screen a R k=exp (-a*‖momentum R k‖):=by
  rw [screen,momentum_norm hr];congr 1;ring

theorem rate_one (b:Bool) (f:Probe) (k:MeanZeroMode):
    (∑' j:Fin 2×Fin 4,rate a R hm e (probeSlots R f) (k,j) b)=formPrice R a (weak a hm e) b f k:=by
  rw [tsum_fintype]
  simp only [rate,δmode,←Finset.sum_div,slot_sum hr,formPrice,symbol,screen_read hr,normPrice]
  ring

include ha
theorem read_series (p:weak a hm e<1) (b:Bool) {f:Probe} (s:Summable (normPrice R f)):
    Summable (formPrice R a (weak a hm e) b f) ∧
    (∑' i,rate a R hm e (probeSlots R f) i b)=∑' k,formPrice R a (weak a hm e) b f k:=by
  have t:=series hr ha hm e p _ (gaussian_price hr s).1 b
  exact ⟨(t.prod).congr (rate_one hr hm e b f),t.tsum_prod.trans (tsum_congr (rate_one hr hm e b f))⟩

include hR in
theorem anisotropic (p:weak a hm e<1) {f:Probe} (s:Summable (normPrice R f)):
    (∑' k,formPrice R a (weak a hm e) true f k)≤susceptibility hr ha m e f ∧
    susceptibility hr ha m e f≤∑' k,formPrice R a (weak a hm e) false f k:=by
  rw [←(read_series hr ha hm e p true s).2,←(read_series hr ha hm e p false s).2]
  exact exact_form hr hR ha hm e p _ (gaussian_price hr s).1

end Volume
end UV.HeatBulk

import UV.HeatBulkCenter
import UV.HeatBulkComplete

/-! A uniform fourth moment bound for any physical square summable direction, with the true tilted probability and no reweighting of the probe. -/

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

open PhotonLimit
open scoped Classical
variable (u:Input)

theorem between (_w:weak a hm e<1):
    Between (weak a hm e) (‖u‖^2) (‖photon hr hR ha m e u‖^2):=by
  rw [measured,←(slot_sum u).tsum_eq]
  exact comparison hr hR ha hm e u (slot_sum u).summable

theorem uniform_moment (w:weak a hm e<1):
    PhotonLimit.Controlled (density hr hR ha m e).law (photon hr hR ha m e u)
      (risk (weak a hm e) (‖u‖^2)):=by
  have l:Tendsto (fun t=>SlabPhoton.cost t u) atTop (𝓝 (‖u‖^2)):=slot_sum u
  have d:Continuous (risk (weak a hm e)):=by unfold risk;fun_prop
  refine limit_four (fun t=>projected_meas hr hR ha e m (cutset t))
    (fun t=>projected_dom hr ha e m (cutset t)) (to_density hr hR ha e)
    (density hr hR ha m e) rfl (exhaust u) ((d.tendsto _).comp l) ?_ (zero_mean hr hR ha e u)
  apply Eventually.of_forall
  intro t
  let k:=fun i:cutset t=>i.val
  have h:=PhotonLimit.finite_four (cut_law (cutset t)) (projected_cont hr hR ha e k m)
    (ceiling (m:=m) hr ha e _) w (projected_second hr hR ha hm e k Subtype.val_injective)
    (restrictedTest (cutset t) t u)
  have b:t.image Prod.fst⊆cutset t:=Finset.Subset.refl _
  simp_rw [restrict_power b u,restrict_pairing b u] at h
  simp only [k,←exponential] at h
  exact h.replace (partial_ae normalized_law u t).symm

def instrument (hr:0<R) (hR:1≤R) (ha:0<a) (w:weak a hm e<1):Input→L[ℝ] (density hr hR ha m e).law.H:=
  (photon hr hR ha m e).mkContinuous (√((1-weak a hm e)⁻¹)) fun x=>by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr (sub_nonneg.mpr w.le)),←div_eq_inv_mul]
    exact (between hr hR ha hm e x w).2 w

end Volume
end UV.HeatBulk

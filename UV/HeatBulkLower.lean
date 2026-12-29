import UV.HeatBulkUnconditional
import UV.HeatBulkForms

/-! Arbitrary real charge on the lower side of the full anisotropic comparison. Neither the finite projection nor the detector requires a weak-charge assumption here. -/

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


variable (u:Sample)
include hR
theorem finite_lower (s:Finset MeanZeroMode) (v:Slots s→ℝ):
    dual (upperPrice (penalty a R hm e (fun i:s=>i.val))) v≤
      variance (commonGaussian 4) (projectedWeight hr ha e m s) (fun X=>pairing v (cut s X)):=by
  let j:=fun i:s=>i.val
  have h:=unconditional (cut_law s) (projected_cont hr hR ha e j m) (ceiling (m:=m) hr ha e s) v
    (sampled_price hr hR ha hm e j Subtype.val_injective) (fun i=>cost_pos hm e (j i.1))
  simpa only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated,j] using h

theorem cylinder_lower (t:Finset (ModeSlot 4)):
    (∑ i∈t,rate a R hm e u i true)≤variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X=>SlabPhoton.cylinder t u (standardized X)):=by
  apply ge_of_tendsto (panel_limit (m:=m) hr hR ha e u t)
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  rw [←match_sum hm e u hs]
  have l:=finite_lower hr hR ha hm e s (restrictedTest s t u)
  simp_rw [restrict_pairing hs u] at l
  exact l

omit hR in
theorem rate_sum (hu:Summable fun i=>u i^2):
    Summable (fun i=>rate a R hm e u i true):=by
  apply hu.of_nonneg_of_le
  · intro i
    exact div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (cost_pos _ _ _))
  exact fun i=>div_le_self (sq_nonneg _) (le_add_of_nonneg_right (cost_pos hm e _))

theorem all_lower {f:Probe} (s:Summable (normPrice R f)):
    Summable (formPrice R a (weak a hm e) true f) ∧
    (∑' k,formPrice R a (weak a hm e) true f k)≤susceptibility hr ha m e f:=by
  have j:=(gaussian_price hr s).1
  have t:=rate_sum (a:=a) (R:=R) hm e _ j
  refine ⟨t.prod.congr (rate_one hr hm e true f),?_⟩
  rw [←(t.tsum_prod.trans (tsum_congr (rate_one hr hm e true f)))]
  have y:=((variance_cont (actual_meas hr hR ha e m) (exact_dom hr ha e m)).tendsto
      (isonormal normalized_law _)).comp (summand_summable normalized_law _ j).hasSum
  apply le_of_tendsto_of_tendsto' t.hasSum y
  intro r
  exact (cylinder_lower hr hR ha hm e _ r).trans_eq (variance_ae _ (partial_ae normalized_law _ r)).symm

end Volume
end UV.HeatBulk

import UV.HeatBulkSampled
import UV.ZeroKuboFull

/-! Application of the two optimized Gaussian inequalities to any finite selection of Fourier modes. Both terms retain the exact factor from the harmonic extension. -/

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


def δmode (a R:ℝ) (hm:0<m) (e:ℝ) (k:MeanZeroMode):=weak a hm e*screen a R k^2
theorem cost_pos (k:MeanZeroMode):0≤δmode a R hm e k:=mul_nonneg (weak_nn hm e) (sq_nonneg _)

include hr ha in
theorem cost_le (k:MeanZeroMode):δmode a R hm e k≤weak a hm e:=by
  have t:0≤latticeFrequency k:=by rw [←frequency_norm];exact norm_nonneg _
  have r:screen a R k≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) t)
  exact mul_le_of_le_one_right (weak_nn hm e) (by nlinarith [(show 0<screen a R k from exp_pos _)])

theorem ceiling (s:Finset MeanZeroMode):
    ∃ C:ℝ,∀ x,logProjected hr ha e m (fun i:s=>i.val) x≤C:=
  ⟨Real.log (maxWeight ha m (frame hr)),fun x=>
    Real.log_le_log (weight_pos ha e m _) (weight_interval ha e m (finiteField hr a _ x)).2⟩

include hR
theorem projected (p:weak a hm e<1) (s:Finset MeanZeroMode) (u:Slots s→ℝ):
    brackets (penalty a R hm e (fun i:s=>i.val)) u
    (variance (commonGaussian 4) (projectedWeight hr ha e m s) (fun X=>pairing u (cut s X))):=by
  let j:=fun i:s=>i.val
  have h:=diagonal (cut_law s) (projected_cont hr hR ha e j m) (ceiling (m:=m) hr ha e s) u
    (sampled_price hr hR ha hm e j Subtype.val_injective)
    (fun i=>cost_pos hm e (j i.1)) (fun i=>(cost_le hr ha hm e (j i.1)).trans_lt p)
  simpa only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated,j] using h

theorem panel_limit (u:Sample) (t:Finset (ModeSlot 4)):
    Tendsto (fun s=>variance (commonGaussian 4) (projectedWeight hr ha e m s)
        (fun X=>SlabPhoton.cylinder t u (standardized X))) atTop
    (𝓝 (variance (commonGaussian 4) (exactWeight hr ha e m) (fun X=>SlabPhoton.cylinder t u (standardized X)))):=
  weight_limit (moments_le_two (cylinder_lp normalized_law t u)) (projected_meas hr hR ha e m)
    (projected_dom hr ha e m) (zero_lt_one.trans_le (normalization hr hR ha e m)).ne'
    (projected_limit hr ha hR e m)

end Volume
end UV.HeatBulk

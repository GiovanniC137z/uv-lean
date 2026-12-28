import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboFieldPrice
import UV.ZeroKuboLogBound
import UV.ZeroKuboFourierLimit

/-! Unexpanded finite-mode comparison for the determinant itself. The curvature coefficient works simultaneously for every torus, every finite projection and every real background. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m)
  (e : ℝ) {I : Type} [Fintype I] (k : I → MeanZeroMode)

def coefficient (a : ℝ) (hm : 0<m) := 1+4*fullConstant a hm
theorem coeff_pos : 0<coefficient a hm :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (full_nn a hm))
def logProjected (hr : 0<R) (ha : 0<a) (e m : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  logAt ha e m (finiteField hr a k X)

include hR
theorem projected_cont (m : ℝ) : Continuous (logProjected hr ha e m k) :=
  continuous_iff_continuousAt.mpr fun X =>
    log_limit (period_gap hr hR) ha e m (finite_uniform hr a k X)

theorem projected_second (hk : Function.Injective k) (X Y : Slots I → ℝ) :
    |logProjected hr ha e m k (X+Y)+logProjected hr ha e m k (X-Y)-
      2*logProjected hr ha e m k X|≤coefficient a hm*e^2*power Y := by
  have h := exact_second_difference hR ha hm (finite_add hr a k X Y) (finite_sub hr a k X Y)
    (controlled hr ha k Y hk) e
  apply h.trans
  unfold coefficient
  have hp : 0≤power Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_nonneg (sq_nonneg e) hp]

theorem cutoff_susceptibility (s : Finset MeanZeroMode) (u : Slots s → ℝ) :
    Between (coefficient a hm*e^2) (power u)
      (variance (commonGaussian 4) (projectedWeight hr ha e m s)
        (fun X => pairing u (cut s X))) := by
  let j := fun i : s => i.val
  have h : ∃ C : ℝ,∀ x,logProjected hr ha e m j x≤C :=
    ⟨Real.log (maxWeight ha m (frame hr)),fun x =>
      Real.log_le_log (weight_pos ha e m _) (weight_interval ha e m (finiteField hr a j x)).2⟩
  have ht := finite_comparison (cut_law s) (projected_cont hr hR ha e j m) h
    (mul_nonneg (coeff_pos hm (a:=a)).le (sq_nonneg e))
    (projected_second hr hR ha hm e j Subtype.val_injective) u
  simpa only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated,j]
    using ht

end UV.SlabPhoton.Harmonics

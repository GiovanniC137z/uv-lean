import UV.PairDiracRepairPulses

/-! Exact Taylor germ of the normalized finite marked source. The small argument in the analytic proof is a variation about zero electric field. It places no restriction on the background hopping multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def loopSum (G V : Sq I) :=
  -(∑' n : ℕ, ((-(G*V))^(n+1)).trace / (n+1))

theorem det_variation (G V : Sq I) (h : ‖G*V‖<1) :
    (1+G*V).det = Complex.exp (loopSum G V) := by
  have hu := twoBand_contractive_det_series (-(G*V)) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at hu

theorem relative_source (D S : Sq I) {V C : ℝ → Sq I}
    (hv : ContinuousAt V 0) (hc : ContinuousAt C 0) (hv0 : V 0 = 0) (hc0 : C 0 = 0) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      (1+D*V e).det/(1+S*C e).det = Complex.exp (loopSum D (V e)-loopSum S (C e)) := by
  have hD' : ContinuousAt (fun e => ‖D*V e‖) 0 := (continuousAt_const.mul hv).norm
  have hS' : ContinuousAt (fun e => ‖S*C e‖) 0 := (continuousAt_const.mul hc).norm
  have hD := hD'.eventually
    (gt_mem_nhds (show ‖D*V 0‖ < 1 by rw [hv0,mul_zero,norm_zero]; exact zero_lt_one))
  have hS := hS'.eventually
    (gt_mem_nhds (show ‖S*C 0‖ < 1 by rw [hc0,mul_zero,norm_zero]; exact zero_lt_one))
  filter_upwards [hD,hS] with e he hf
  rw [det_variation _ _ he,det_variation _ _ hf,Complex.exp_sub]

theorem open_variation (D V : Sq I) (hv : ‖D*V‖<1) :
    HasSum (fun n : ℕ => (-(D*V))^n * D) (Ring.inverse (1+D*V) * D) := by
  have h : ‖-(D*V)‖<1 := by rwa [norm_neg]
  have hg : HasSum (fun n : ℕ => (-(D*V))^n) (Ring.inverse (1-(-(D*V)))) := by
    rw [NormedRing.inverse_one_sub _ h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  rw [sub_neg_eq_add] at hg
  exact hg.mul_right D

end UV.FixedShell

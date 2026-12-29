import UV.PhotonLimitCounting
import UV.PhotonLimitModulus

/-! Both the finite free and interacting spatial covariance have exact integral representations on momentum cells. The interacting identity uses the actual time-limit state. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable {S:Cell} {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A:Input→L[ℝ] H}

open Mesh
theorem Invariant.density (h:Invariant S A) {v w:Spatial} (e:S.Coherent A v w) (x y:Spatial)
    (t s:ℝ) {M:ℝ} (m:0≤M) (b:∀ k,|S.echo A k v w (t-s)|≤M):
    ⟪A (S.sensor x v t),A (S.sensor y w s)⟫=
      ∫ q,profile S.R (x-y) (fun k=>S.echo A k v w (t-s)) q:=by
  have g:=((S.signal_sum x v t).hasSum.mapL A).mapL (innerSL ℝ (A (S.sensor y w s)))
  rw [real_inner_comm]
  apply g.unique
  refine (density_sum S.hr m b (x-y)).congr_fun fun k=>?_
  change ⟪A (S.sensor y w s),A (S.signal x v t k)⟫=_
  rw [real_inner_comm,h.counted,e,phase_cos,Mesh.amplitude]
  have u:=S.factor_sq k
  linear_combination (cos ⟪p S.R k,x-y⟫*S.echo A k v w (t-s))*u

theorem TimeLimit.density (D:S.TimeLimit) {δ:ℝ} (h:Maxwell D.P δ D.A) (a:δ<1)
    (v x y:Spatial) (t s:ℝ):
    D.cov (S.sensor x v t) (S.sensor y v s)=
      ∫ q,profile S.R (x-y) (fun k=>S.echo D.A k v v (t-s)) q:=by
  have :=slope_pos a
  exact D.inv.density (D.coherent v) x y t s (by positivity) (fun _=>D.echo_abs h a _ _ _ _)

theorem core_abs (q v w:Spatial) (t:ℝ):|core q v w t|≤‖v‖*‖w‖:=by
  rw [core,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (abs_nonneg _)))).trans
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul (trans_le _ _) (trans_le _ _)
    (norm_nonneg _) (norm_nonneg _))


end Cell
end UV.PhotonLimit

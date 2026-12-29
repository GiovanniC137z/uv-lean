import UV.OpticalEndpointLightForm

/-! Uniform control of high occupation by the free number form. Compactness at each fixed level is inherited from the remaining degrees of freedom. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem heads (x:M.D) (N:ℕ):
    (N:ℝ)*M.k*‖M.base x‖^2≤
      N*M.k*(∑ n∈Finset.range N,‖M.base x n‖^2)+‖M.into x‖^2:=by
  have l:=M.pos.le
  have s:HasSum (fun n:ℕ=>M.k*((n:ℝ)*‖M.base x n‖^2)) (M.k*‖M.lower x‖^2):=by
    rw [(squares (M.lower x)).unique (M.dec_sq x)]
    exact (M.occupation x).hasSum.mul_left _
  let f:=fun n=>‖M.base x n‖^2
  have t:HasSum ((↑(Finset.range N):Set ℕ).indicator f)
      (∑ n∈Finset.range N,(↑(Finset.range N):Set ℕ).indicator f n):=hasSum_sum_of_ne_finset_zero (s:=Finset.range N) (f:=(↑(Finset.range N):Set ℕ).indicator f)
    (fun _ h=>indicator_of_notMem h _)
  rw [Finset.sum_congr (s₂:=Finset.range N) rfl (fun _ h=>indicator_of_mem (s:=(↑(Finset.range N):Set ℕ)) h f)] at t
  apply le_trans _ (add_le_add (le_refl _) ((le_add_of_nonneg_left (sq_nonneg _)).trans (M.domination x)))
  refine hasSum_le ?_ ((squares (M.base x)).mul_left _) ((t.mul_left _).add s)
  intro n
  by_cases b:n∈Finset.range N
  · rw [indicator_of_mem (s:=(↑(Finset.range N):Set ℕ)) b]
    exact le_add_of_nonneg_right (by positivity)
  rw [indicator_of_notMem (s:=(↑(Finset.range N):Set ℕ)) b,mul_zero,zero_add,mul_comm (N:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr b))) (sq_nonneg _)) l

theorem point_subseq (x:ℕ→M.D) (C:ℝ) (h:∀ i,‖M.into (x i)‖≤C):
    ∃ a:ℕ→Z,∃ u:ℕ→ℕ,StrictMono u ∧ ∀ n,Tendsto (fun i=>M.base (x (u i)) n) atTop (𝓝 (a n)):=by
  obtain ⟨K,k,b⟩:=(show IsCompactOperator M.J from M.comp).image_closedBall_subset_compact C
  have t:∀ j,(fun n=>M.base (x j) n)∈Set.pi univ (fun _=>K):=by
    intro j n _
    exact b ⟨(x j).val n,mem_closedBall_zero_iff.mpr
      ((lp.norm_apply_le_norm (by norm_num) _ n).trans ((M.first _).trans (h _))),rfl⟩
  obtain ⟨a,_,u,s,m⟩:=(isCompact_univ_pi (fun _=>k)).tendsto_subseq t
  exact ⟨a,u,s,tendsto_pi_nhds.mp m⟩

end Mode

end UV.RadialLight

import UV.OpticalEndpointLightTail

/-! A sequence of bounded interacting form norm has a strongly convergent subsequence in the physical Hilbert space, without any uniform upper cutoff in occupation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem strong_subseq (x:ℕ→M.D) (C:ℝ) (h:∀ i,‖M.into (x i)‖≤C):
    ∃ u:ℕ→ℕ,StrictMono u ∧ CauchySeq (fun i=>M.base (x (u i))):=by
  obtain ⟨a,u,s,t⟩:=M.point_subseq x C h
  refine ⟨u,s,?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq]
  refine tendsto_order.mpr ⟨fun b w=>.of_forall fun _=>w.trans_le dist_nonneg,?_⟩
  intro ε p
  have k:=M.pos
  obtain ⟨N,r⟩:=exists_nat_gt (((C+C)^2+1)/(M.k*ε^2))
  have v:0<(N:ℝ):=lt_trans (by positivity) r
  rw [div_lt_iff₀ (by positivity),←mul_assoc] at r
  let z:=fun (i:ℕ×ℕ)=>x (u i.1)-x (u i.2)
  let f:=fun (i:ℕ×ℕ) (n:ℕ)=>‖M.base (z i) n‖^2
  have d:Tendsto (fun i=>(N:ℝ)*M.k*(∑ n∈Finset.range N,f i n)) (atTop ×ˢ atTop) (𝓝 0):=by
    have j (n:ℕ) (_:n∈Finset.range N):Tendsto (fun i=>f i n)
        (atTop ×ˢ atTop) (𝓝 0):=by
      simpa only [f,z,map_sub,lp.coeFn_sub,Pi.sub_apply,Function.comp_def,sub_self,norm_zero,
        zero_pow (by decide:(2:ℕ)≠0)] using
        (((t n).comp (tendsto_fst (f:=atTop) (g:=atTop))).sub
          ((t n).comp tendsto_snd)).norm.pow 2
    simpa using (tendsto_finset_sum (f:=fun n i=>f i n) (a:=fun _=>0) _ j).const_mul ((N:ℝ)*M.k)
  filter_upwards [d.eventually (gt_mem_nhds zero_lt_one)] with i l
  rw [dist_eq_norm,←map_sub,←sq_lt_sq₀ (norm_nonneg _) p.le]
  apply lt_of_mul_lt_mul_left _ (mul_pos v k).le (a:=(N:ℝ)*M.k)
  have b:‖M.into (z i)‖≤C+C:=by
    rw [show z i=x (u i.1)-x (u i.2) from rfl,map_sub]
    exact (norm_sub_le ..).trans (add_le_add (h _) (h _))
  exact (M.heads (z i) N).trans_lt ((add_lt_add_of_lt_of_le l
    (pow_le_pow_left₀ (norm_nonneg _) b 2)).trans ((add_comm _ _).trans_lt r))

end Mode

end UV.RadialLight

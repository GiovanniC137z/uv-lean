import UV.PhotonLimitSelection

/-! In a Hilbert space, bounded tail minimizers are Cauchy by the parallelogram law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Spectral

theorem minima [CompleteSpace H] (f:ℕ→H) {M:ℝ} (a:∀ n,‖f n‖≤M):
    ∃ v:ℕ→H,(∀ n,v n∈hull f n) ∧ ∃ z:H,Tendsto v atTop (𝓝 z):=by
  choose v b h using select f
  have u:BddAbove (range (floorCost f)):=by
    refine ⟨M^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (lower _ (on_tail f le_rfl)).trans (pow_le_pow_left₀ (norm_nonneg _) (a n) _)
  let K:=⨆ n,floorCost f n
  have r:Tendsto (floorCost f) atTop (𝓝 K):=tendsto_atTop_ciSup (monotone f) u
  have c:CauchySeq v:=by
    refine Metric.cauchySeq_iff.mpr fun ε p=>?_
    have t:=r.add gaps
    rw [add_zero] at t
    have hε:0<ε^2/16:=by positivity
    obtain ⟨N,l⟩:=eventually_atTop.1 ((r.eventually (lt_mem_nhds (sub_lt_self K hε))).and
      (t.eventually (gt_mem_nhds (lt_add_of_pos_right K hε))))
    refine ⟨N,fun i g j d=>?_⟩
    have e:=midpoint_cost f (tail f g (b i)) (tail f d (b j))
    apply (sq_lt_sq₀ dist_nonneg p.le).mp
    have i₁:‖v i‖^2≤K+ε^2/16:=(h i).trans (l i g).2.le
    have j₁:‖v j‖^2≤K+ε^2/16:=(h j).trans (l j d).2.le
    have n₁:K-ε^2/16<floorCost f N:=(l N le_rfl).1
    linarith
  exact ⟨v,b,cauchySeq_tendsto_of_complete c⟩

end ConvexLimit
end UV.PhotonLimit

import UV.HeatLinkScoreMoments
import UV.HeatLinkScoreReweight

/-! Joint passage to the limit in the integration-by-parts equalities and the sharp variance bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.PhotonLimit
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
  {P : I → Weight μ} {A : Weight μ} {K : ℝ}
  (b : ∀ i,∀ᵐ x ∂μ,‖(P i).f x‖ ≤ K)
  (h : ∀ᵐ x ∂μ,Tendsto (fun i => (P i).f x) l (𝓝 (A.f x)))

include b h
theorem transfer {Y : I → Ω → ℝ} {U : I → Lp ℝ 2 μ} {z : Lp ℝ 2 μ}
    {S H : I → Ω → ℝ} {s f : Ω → ℝ} {c k δ r : ℝ} {q : I → ℝ}
    (e : ∀ i,⇑(U i) =ᵐ[μ] Y i) (p : Tendsto U l (𝓝 z))
    (m : ∀ i,Measurable (S i)) (d : ∀ᶠ i in l,∀ x,‖S i x‖ ≤ c)
    (t : ∀ᵐ x ∂μ,Tendsto (fun i => S i x) l (𝓝 (s x)))
    (n : ∀ i,Measurable (H i)) (g : ∀ᶠ i in l,∀ x,‖H i x‖ ≤ k)
    (y : ∀ᵐ x ∂μ,Tendsto (fun i => H i x) l (𝓝 (f x)))
    (w : Tendsto q l (𝓝 r))
    (a : ∀ i,Moments (P i) (Y i) (S i) (H i) (q i) δ) :
    Moments A z s f r δ := by
  have v : ∀ᶠ i in l,∀ x, ‖S i x ^ 2‖ ≤ c^2 := by
    filter_upwards [d] with i hi
    exact fun x => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hi x) _)
  have u := bounded_mean b h (F:=fun i x => S i x ^ 2) (f:=fun x => s x ^ 2)
    (fun i => (m i).pow_const 2) v (t.mono fun _ hx => hx.pow 2)
  have j := square_limit b h e p
  refine ⟨tendsto_nhds_unique (linear_limit b h e p) (tendsto_const_nhds.congr
    (fun i => (a i).linear.symm)),tendsto_nhds_unique (bounded_mean b h m d t)
    (tendsto_const_nhds.congr (fun i => (a i).centered.symm)),?_,?_,?_⟩
  · exact tendsto_nhds_unique j (((w.add (bounded_mean b h n g y)).add u).congr
      fun i => (a i).decomposition.symm)
  · exact tendsto_nhds_unique (product_limit b h e p m d t)
      ((j.sub w).congr fun i => (a i).cross.symm)
  exact fun l => le_of_tendsto_of_tendsto' u (w.const_mul _) fun i => (a i).fluctuation l


end UV.HeatBulk.Score

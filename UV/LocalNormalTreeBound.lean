import UV.LocalNormalCharge

/-! A summable majorant for the internal matter product times one cluster penalty at each non-root vertex. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
variable {I:Type} {m:ℕ}
namespace Network
variable (G:Network n m I)

theorem shorten (x:Rel) (d:ℝ) (a:0≤d) (r:V→ℕ) (i j:V)
    (u:r j<r i) (h:G.near x d i j):
    G.bill r x i*weight 4 d≤weight 4 ‖anchor x i-anchor x j‖:=by
  rcases h with h|h
  · exact (mul_le_of_le_one_right (G.bill_nn ..) (weight_le _ a)).trans
      (G.charge_internal r x i j u h)
  exact (mul_le_of_le_one_left (weight_pos _ a).le (G.bill_le ..)).trans
    (decreasing _ (norm_nonneg _) h)

theorem combine (x:Rel) (d:ℝ) (a:0≤d) (t:Crosses (G.near x d)):
    G.decayProduct x*weight (4*n) d≤treeSum x:=by
  obtain ⟨p,r,h⟩:=parent t
  have b:weight (4*n) d=(weight 4 d)^n:=by rw [weight,pow_mul,←inv_pow,weight]
  rw [b,←G.allocate r x,Fin.prod_univ_succ]
  have e:(∏ _i:Fin n,weight 4 d)=weight 4 d^n:=by simp
  refine le_trans ?_ (tree_bound x (r:=r) (p:=p) (fun i=>(h i).1))
  rw [mul_assoc,←e,←Finset.prod_mul_distrib]
  have a1 (i:Fin n):0≤G.bill r x i.succ*weight 4 d:=
    mul_nonneg (G.bill_nn ..) (weight_pos _ a).le
  refine (mul_le_of_le_one_left (Finset.prod_nonneg (fun i _=>a1 i)) (G.bill_le ..)).trans ?_
  exact Finset.prod_le_prod (fun i _=>a1 i) (fun i _=>G.shorten x d a r _ _ (h i).1 (h i).2)

theorem tree_integral [Fintype I] {α:Type} [MeasurableSpace α] {μ:Measure α}
    [IsFiniteMeasure μ] {f:α × Rel→ℂ} (m:Measurable f)
    {K:ℝ} (p:0≤K)
    (h:∀ a x d,0≤d→G.AtCut x d→‖f (a,x)‖≤K*(G.decayProduct x*weight (4*n) d)):
    Integrable f (μ.prod volume):=by
  apply ((integrable_const (μ:=μ) K).mul_prod (tree_i n)).mono' m.aestronglyMeasurable
  filter_upwards with y
  obtain ⟨d,b,u,e⟩:=G.bottleneck y.2
  exact (h y.1 y.2 d b u).trans (mul_le_mul_of_nonneg_left (G.combine y.2 d b e) p)

end Network
end UV.LocalNormal

import UV.PhotonLimitClosed

/-! The joint graph keeps each free representative as well as the interacting limit. It is a closed linear subspace with uniform control on the box sequence. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


open scoped BoundedContinuousFunction
open BoundedContinuousFunction
abbrev Joint (Y:Law):=(ℕ→ᵇInput)×Y.H

def bond:Submodule ℝ (Joint G.law) where
  carrier:={u|G.chain.Match (fun n=>(G.D n).A (u.1 n)) u.2}
  zero_mem':=by
    change G.chain.Match (fun n=>(G.D n).A 0) 0
    simpa only [map_zero] using G.chain.basic 0
  add_mem':=by
    intro u v a b
    change G.chain.Match (fun n=>(G.D n).A (u.1 n+v.1 n)) (u.2+v.2)
    simp only [map_add]
    exact Chart.Match.add a b
  smul_mem':=by
    intro r u a
    change G.chain.Match (fun n=>(G.D n).A (r • u.1 n)) (r • u.2)
    simp only [map_smul]
    exact Chart.Match.smul a r

theorem capped {u v:Joint G.law} (n:ℕ):
    dist ((G.D n).A (u.1 n)) ((G.D n).A (v.1 n))≤slope (δ C q)*dist u v:=by
  refine ((G.cmp n).dist (f:=(G.D n).A.toLinearMap) G.small (u.1 n) (v.1 n)).trans
    (mul_le_mul_of_nonneg_left ?_ (slope_pos G.small).le)
  exact (dist_coe_le_dist n).trans (le_max_left ..)

theorem complete:IsClosed (G.bond:Set (Joint G.law)):=by
  apply IsSeqClosed.isClosed
  intro f z h t
  change G.chain.Match (fun n=>(G.D n).A (z.1 n)) z.2
  intro ε p
  have y:=slope_pos G.small
  obtain ⟨i,r⟩:=(t.eventually (Metric.ball_mem_nhds _ (by positivity : 0<ε/2/(1+slope (δ C q))))).exists
  have q₁:dist z (f i)*(1+slope (δ C q))<ε/2:=(lt_div_iff₀ (by positivity)).mp
    (by rw [dist_comm];exact r)
  have q₂:dist z (f i)≤ε/2:=by nlinarith [dist_nonneg (x:=z) (y:=f i)]
  have u:G.chain.Match (fun n=>(G.D n).A ((f i).1 n)) (f i).2:=h i
  obtain ⟨b,l,d⟩:=u (ε/2) (by linarith)
  refine ⟨b,fun n=>?_,?_⟩
  · exact (dist_triangle _ ((G.D n).A ((f i).1 n)) _).trans
      (by linarith [G.capped (u:=z) (v:=f i) n,l n,dist_nonneg (x:=z) (y:=f i)])
  have o:dist z.2 (f i).2≤dist z (f i):=le_max_right ..
  exact (dist_triangle _ (f i).2 _).trans (by linarith)

end Family
end Cell
end UV.PhotonLimit

import UV.PhotonLimitTimeMatrices

/-! Identification of the limiting spatial integrand. Averaging is used only to represent already convergent matrix elements. It cannot change their limit. -/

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
open Parameters Mesh ConvexLimit
namespace Family
variable {P:Parameters} {C q:ℝ} {G:Family P C q}
namespace Average
variable (W:G.Average) {u:Spatial}

def wave (v x:Spatial) (t:ℝ) (i:ℕ):=profile (G.S i).R x
  (fun k=>(G.S i).echo (G.D i).A k v v t)
def integrand (v x:Spatial) (t:ℝ) (n:ℕ) (u:Spatial):=
  (W.B n).avg (fun i=>wave (G:=G) v x t i u)
def sizeBound (C q:ℝ) (v:Spatial):=slope (δ C q)*‖v‖*(slope (δ C q)*‖v‖)
theorem size_nn (C q:ℝ) (v:Spatial):0≤sizeBound C q v:=mul_self_nonneg _

theorem waves_int (v x:Spatial) (t:ℝ) (n:ℕ):
    Integrable (wave (G:=G) v x t n):=profile_int (G.S n).hr (size_nn _ _ v)
      (fun k=>(G.D n).echo_abs (G.cmp n) G.small k v v t) _

theorem weighted_int (v x:Spatial) (t:ℝ) (n:ℕ):
    Integrable (W.integrand v x t n):=by
  unfold integrand
  simp only [Blend.scalar]
  exact integrable_finset_sum _ fun _ _=>(waves_int (G:=G) v x t _).const_mul _

theorem integral_formula (v x:Spatial) (t:ℝ) (n:ℕ):
    (∫ u,W.integrand v x t n u)=
      (W.B n).avg (fun i=>∫ u,wave (G:=G) v x t i u):=by
  simp only [integrand,Blend.scalar,integral_finset_sum _ fun _ _=>
    (waves_int (G:=G) v x t _).const_mul _,integral_const_mul]

theorem wave_bound (v x:Spatial) (t:ℝ) (n:ℕ) (e:u≠0):
    ‖W.integrand v x t n u‖≤wall u*sizeBound C q v:=
  (W.B n).within fun i _=>profile_le (G.S i).hr (size_nn _ _ v)
    (fun k=>(G.D i).echo_abs (G.cmp i) G.small k v v t) x e

end Average

end Family
end Cell
end UV.PhotonLimit

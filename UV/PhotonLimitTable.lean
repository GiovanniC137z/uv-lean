import UV.PhotonLimitFamily
import UV.PhotonLimitModulus
import UV.PhotonLimitAllChannels

/-! The complete countable table of dimensionless paired covariances, with one exceptional null set and one choice of positive averaging weights. -/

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
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


def tab (n:ℕ) (v w:Spatial) (t:ℝ):Spatial→ℝ:=
  Mesh.lift (G.S n).R (fun k=>(G.S n).echo (G.D n).A k v w t)

theorem tab_meas (n:ℕ) (v w:Spatial) (t:ℝ):Measurable (G.tab n v w t):=lift_m ..
theorem tab_bound (n:ℕ) (v w:Spatial) (t:ℝ) (u:Spatial):
    |G.tab n v w t u|≤slope (δ C q)*‖v‖*(slope (δ C q)*‖w‖):=by
  have :=slope_pos G.small
  exact lift_abs (by positivity) (fun k=>(G.D n).echo_abs (G.cmp n) G.small k v w t) _ _

abbrev Channel:=Fin 3×Fin 3×ℚ
def axisTable (n:ℕ) (j:Channel):=G.tab n (axis j.1).val (axis j.2.1).val j.2.2

structure Average where
  r:ℕ→ℕ
  late:Tendsto r atTop atTop
  B:∀ n,Blend (r n)
  joint:∀ᵐ u:Spatial ∂volume,∀ j:Channel,∃ z:ℝ,Tendsto
    (fun n=>(B n).avg (fun i=>G.axisTable i j u)) atTop (𝓝 z)

theorem average:Nonempty G.Average:=by
  have e (n:ℕ) (j:Channel) (u:Spatial):|G.axisTable n j u|≤slope (δ C q)*slope (δ C q):=by
    have a:=G.tab_bound n (axis j.1).val (axis j.2.1).val j.2.2 u
    rw [(axis _).property,(axis _).property,mul_one] at a
    exact a
  obtain ⟨r,l,B,g,_,z⟩:=arrays (μ:=volume) G.axisTable (fun _ _=>G.tab_meas ..) e
    Mesh.guard (by unfold Mesh.guard shell;fun_prop) guard_int guard_pos
  exact ⟨r,l,B,z.mono fun x b j=>⟨g j x,b _⟩⟩

end Family
end Cell
end UV.PhotonLimit

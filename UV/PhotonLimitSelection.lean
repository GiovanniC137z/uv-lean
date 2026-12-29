import UV.PhotonLimitMesh
import Mathlib.Analysis.Convex.Combination

/-! Closest-point construction in the convex hulls of successive tails. A bounded Hilbert sequence admits strong approximants made from finite positive averages. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Spectral
def hull (f:ℕ→H) (n:ℕ):=convexHull ℝ (f '' Ici n)
def costs (f:ℕ→H) (n:ℕ):=(fun x=>‖x‖^2) '' hull f n
def floorCost (f:ℕ→H) (n:ℕ):=sInf (costs f n)

variable (f:ℕ→H)

theorem on_tail {n m:ℕ} (s:n≤m):f m∈hull f n:=subset_convexHull ℝ _ ⟨m,s,rfl⟩
theorem nonempty (n:ℕ):(costs f n).Nonempty:=⟨_,f n,on_tail _ le_rfl,rfl⟩
theorem below (n:ℕ):BddBelow (costs f n):=⟨0,by rintro _ ⟨v,_,rfl⟩;exact sq_nonneg _⟩
theorem lower {n:ℕ} {v:H} (a:v∈hull f n):floorCost f n≤‖v‖^2:=
  csInf_le (below f n) ⟨v,a,rfl⟩
theorem tail {n m:ℕ} (a:n≤m):hull f m⊆hull f n:=
  convexHull_mono (image_mono (Ici_subset_Ici.mpr a))
theorem monotone:Monotone (floorCost f):=by
  intro n m a
  refine le_csInf (nonempty f m) ?_
  rintro _ ⟨v,hv,rfl⟩
  exact lower _ (tail _ a hv)
theorem select (n:ℕ):∃ v∈hull f n,‖v‖^2≤floorCost f n+gap n:=by
  obtain ⟨z,⟨v,b,rfl⟩,u⟩:=exists_lt_of_csInf_lt (nonempty f n)
    (show sInf (costs f n)<floorCost f n+gap n from lt_add_of_pos_right _ (gap_pos _))
  exact ⟨v,b,u.le⟩
theorem midpoint_cost {n:ℕ} {v w:H} (a:v∈hull f n) (b:w∈hull f n):
    dist v w^2≤2*(‖v‖^2+‖w‖^2)-4*floorCost f n:=by
  have z:=(convex_convexHull ℝ _ :Convex ℝ (hull f n)) a b
    (by norm_num:(0:ℝ)≤1/2) (by norm_num:(0:ℝ)≤1/2) (by norm_num)
  rw [←smul_add] at z
  have e:=lower _ z
  rw [norm_smul,Real.norm_of_nonneg (by norm_num: (0:ℝ)≤1/2)] at e
  rw [dist_eq_norm]
  linarith [parallelogram_law_with_norm ℝ v w]

end ConvexLimit
end UV.PhotonLimit

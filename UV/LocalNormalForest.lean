import UV.LocalNormalTreeIntegral

/-! At fixed order one majorant works for every choice of the connecting edges, even when the choice depends on all the vertex locations. -/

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

open scoped Classical

def trees (n:ℕ):Finset (Fin n→Fin (n+1)):=
  Finset.univ.filter (fun p=>Function.Injective (differences p))

def treeSum (x:Rel):ℝ:=∑ p∈trees n,price (differences p x)

theorem tree_nn (x:Rel):0≤treeSum x:=
  Finset.sum_nonneg fun _ _=>price_nonneg _

theorem tree_i (n:ℕ):Integrable (treeSum (n:=n)):=
  integrable_finset_sum _ (fun p g=>edge_i p (Finset.mem_filter.mp g).2)

theorem tree_bound (x:Rel) {p:Fin n→V} {r:V→ℕ} (a:∀ i,r (p i)<r i.succ):
    (∏ i:Fin n,weight 4 ‖anchor x i.succ-anchor x (p i)‖)≤treeSum x:=by
  have t:p∈trees n:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rooted_injective a⟩
  simpa only [price,differences,LinearMap.coe_mk,AddHom.coe_mk,anchor,Fin.cases_succ] using
    Finset.single_le_sum (f:=fun q=>price (differences q x))
      (fun _ _=>price_nonneg _) t

theorem decreasing (k:ℕ) {r s:ℝ} (a:0≤r) (e:r≤s):weight k s≤weight k r:=by
  rw [weight,weight,←one_div,←one_div ((1+r)^k)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add_left e _) _)


end UV.LocalNormal

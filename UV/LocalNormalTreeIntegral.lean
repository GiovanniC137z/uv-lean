import UV.LocalNormalTree

/-! The tree edge differences provide invertible linear coordinates. A summable envelope is obtained by summing over the finitely many good parent maps. -/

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

def differences (p:Fin n→V):Rel→ₗ[ℝ]Rel where
  toFun x i:=x i-anchor x (p i)
  map_add' x y:=by
    funext i
    have h:anchor (x+y) (p i)=anchor x (p i)+anchor y (p i):=by
      cases p i using Fin.cases <;> simp [anchor]
    simp only [Pi.add_apply,h]
    abel
  map_smul' c x:=by
    funext i
    have h:anchor (c • x) (p i)=c • anchor x (p i):=by
      cases p i using Fin.cases <;> simp [anchor]
    simp [h,smul_sub]

theorem rooted_injective {p:Fin n→V} {r:V→ℕ} (h:∀ i,r (p i)<r i.succ):
    Function.Injective (differences p):=by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x e
  have y (i:Fin n):x i=anchor x (p i):=sub_eq_zero.mp (congrFun e i)
  by_contra bad
  have g:(Finset.univ.filter (fun i:Fin n=>x i≠0)).Nonempty:=by
    by_contra z
    apply bad
    funext i
    by_contra q
    exact z ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩
  obtain ⟨i,m,a⟩:=Finset.exists_min_image _ (fun i:Fin n=>r i.succ) g
  have t:=(Finset.mem_filter.mp m).2
  have d:=h i
  rw [y] at t
  cases u:p i using Fin.cases with
  | zero=>simp [u,anchor] at t
  | succ j=>
    rw [u] at d
    exact not_lt.mpr (a j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [u,anchor] using t⟩)) d

def price (x:Rel):ℝ:=∏ i,weight 4 ‖x i‖
theorem price_nonneg (x:Rel):0≤price x:=
  Finset.prod_nonneg fun _ _=>(weight_pos _ (norm_nonneg _)).le

theorem price_i (n:ℕ):Integrable (price (n:=n)):=by
  exact Integrable.fintype_prod (f:=fun _:Fin n=>fun x:S=>weight 4 ‖x‖) (μ:=fun _=>volume)
    (fun _=>w_integrable (by norm_num [finrank_euclideanSpace]))

theorem edge_i (p:Fin n→V) (h:Function.Injective (differences p)):
    Integrable (fun x=>price (differences p x)):=by
  let e:Rel ≃L[ℝ] Rel:=(LinearEquiv.ofInjectiveEndo _ h).toContinuousLinearEquiv
  simpa only [add_zero] using UV.routing_integrable volume e 0 (price_i n)


end UV.LocalNormal

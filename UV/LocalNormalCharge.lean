import UV.LocalNormalBottleneck
import UV.LocalNormalForest

/-! Pay for each step of the selected tree exactly once. An internal contraction is assigned to the higher-ranked endpoint. -/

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

variable (r:Fin (n+1)→ℕ) (x:Fin n→S)

def shift (e:Fin m):S:=anchor x (G.src e)-anchor x (G.dst e)
def higher (e:Fin m):V:=if r (G.dst e)<r (G.src e) then G.src e else G.dst e
def bill (i:V):ℝ:=∏ e∈Finset.univ.filter (fun e=>G.higher r e=i),weight 4 ‖G.shift x e‖
def decayProduct:ℝ:=∏ e:Fin m,weight 4 ‖G.shift x e‖

theorem allocate:(∏ i:V,G.bill r x i)=G.decayProduct x:=
  Finset.prod_fiberwise _ _ _

theorem bill_nn (i:V):0≤G.bill r x i:=
  Finset.prod_nonneg fun _ _=>(weight_pos _ (norm_nonneg _)).le
theorem bill_le (i:V):G.bill r x i≤1:=
  Finset.prod_le_one (fun _ _=>(weight_pos _ (norm_nonneg _)).le)
    (fun _ _=>weight_le _ (norm_nonneg _))

theorem charge_one (e:Fin m):G.bill r x (G.higher r e)≤weight 4 ‖G.shift x e‖:=by
  let U:=Finset.univ.filter (fun l=>G.higher r l=G.higher r e)
  have k:e∈U:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  unfold bill
  rw [←Finset.prod_erase_mul _ _ k]
  apply mul_le_of_le_one_left (weight_pos _ (norm_nonneg _)).le
  exact Finset.prod_le_one (fun _ _=>(weight_pos _ (norm_nonneg _)).le)
    (fun _ _=>weight_le _ (norm_nonneg _))

theorem charge_internal (i j:V) (b:r j<r i) (h:G.Edge i j):
    G.bill r x i≤weight 4 ‖anchor x i-anchor x j‖:=by
  obtain ⟨e,u|u⟩:=h
  · simpa only [higher,shift,u.1,u.2,if_pos b] using G.charge_one r x e
  rw [norm_sub_rev]
  simpa only [higher,shift,u.1,u.2,if_neg b.not_gt] using G.charge_one r x e

end Network
end UV.LocalNormal

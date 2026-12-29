import UV.LocalNormalTreeBound

/-! Midpoint shifts cost only a polynomial in the displacement scale. Point interactions have zero shift, so their scalar tails need only four powers in three dimensions. -/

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

theorem offset_cost {d R:ℝ} (a:0≤d) (p:0≤R) (k:ℕ):
    weight k (max 0 (d-2*R))≤(1+2*R)^k*weight k d:=by
  let b:=max 0 (d-2*R)
  have t:0≤b:=le_max_left _ _
  have v:d-2*R≤b:=le_max_right _ _
  change weight k b≤_
  rw [weight,weight,←one_div,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem offset_distance (x y u v:S) {R d:ℝ}
    (a:‖u-x‖≤R) (b:‖v-y‖≤R) (h:d≤‖x-y‖):max 0 (d-2*R)≤‖u-v‖:=by
  have l:=norm_sub_le (x-v) (y-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev y] at l
  have o:=norm_sub_le (u-v) (u-x)
  rw [sub_sub_sub_cancel_left] at o
  exact max_le (norm_nonneg _) (by linarith)

variable [LinearOrder I] [Fintype I]
variable {α:Type} {f:I→α→Sample (Fin (n+1))→ℂ}

theorem with_offsets (F:NormalField) (h:∀ i,Tame (f i))
    (r:∀ a,respects G.tag (fun i=>f i a)) (k:ℕ):
    ∃ K:ℝ,0≤K ∧ ∀ a t x z d R,0≤d→0≤R→G.AtCut x d→
      (∀ i,‖z i-anchor x i‖≤R)→
      ‖fieldLinks F t z (fun i=>f i a)‖≤K*((1+2*R)^k*weight k d):=by
  obtain ⟨K,p,e⟩:=decay F G.tag h r k
  refine ⟨K,p,fun a t x z d R u v c b=>?_⟩
  obtain ⟨l,m⟩:=e a t z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (offset_cost u v _) p)
  rcases c with w|⟨q,g,s⟩
  · rw [w,show max 0 (0-2*R)=0 from max_eq_left (by linarith)]
    simpa [weight] using l
  exact m q g _ (le_max_left _ _) (fun i j a=>offset_distance _ _ _ _ (b i) (b j) (s i j a))

end Network
end UV.LocalNormal

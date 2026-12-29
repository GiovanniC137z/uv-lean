import UV.LocalNormalJoint
import UV.LocalNormalSpinFourier

/-! The full relative-center assertion and volume limit for the joint expansion. Self-contractions and disjoint matter components are included. -/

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
local notation "Y" => Sample (Fin (n+1))
local notation "Sl" => (Fin (n+1)→ℝ)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))
local notation "J" => (Fin m ⊕ Fin (n+1))
variable (P:Depth) (w:Fin m→Wick) (k:Fin (n+1)→ℕ) (b:Fin (n+1)→ℂ)

theorem unboost (j:J) (z:Z) (x:Y):G.factor P w k b j z x=
    G.unitPrice j z*G.boost P w k b j z x:=by
  cases j with
  | inl e=>
    have a:(((1+‖G.shift z.2 e‖)^4:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [boost,unitPrice,weight,Complex.ofReal_inv,inv_mul_cancel_left₀ a]
  | inr i=>simp [unitPrice,boost]

theorem price_full (z:Z):(∏ j,‖G.unitPrice j z‖)=G.decayProduct z.2:=by
  rw [Fintype.prod_sum_type]
  simp only [unitPrice,norm_one,Finset.prod_const_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ (norm_nonneg _)).le,decayProduct]

variable [LinearOrder I] [Fintype I]
def joint (F:NormalField) (z:Z):ℂ:=groups G.owns (G.factor P w k b) id anchor F z

theorem joint_extensive (F:NormalField) (T:ℝ):
    Extends (times T (n+1)) (G.joint P w k b F):=by
  apply extensive
  refine G.rooted F G.owns (G.factor_m P w k b) measurable_id anchor_m
    (G.boost_tame P w k b) (G.boost_local P w k b) _ (G.unboost P w k b)
    (fun _=>0) (fun _=>le_rfl) (by simp) zero_le_one ?_
  intro z
  rw [G.price_full]
  simp

end Network
end UV.LocalNormal

import UV.HeatBulkMixed

/-! A direct covariance estimate with the log determinant still inside its normalized expectation. The upper comparison uses the midpoint integral inequality and the lower one uses translated geometric means. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def mark (V:Cube n→ℝ) (u:Cube n) (c t:ℝ) (x:Cube n):=
  (diff V x (t • u)+c*t^2)/2
def changed (V:Cube n→ℝ) (u:Cube n) (c t:ℝ) (x:Cube n):=V x+mark V u c t x

theorem changed_bound (hv:BoundedLog V) (u:Cube n) (c t:ℝ):BoundedLog (changed V u c t):=by
  obtain ⟨M,b⟩:=hv.top
  refine ⟨?_,M+c*t^2/2,fun x=>?_⟩
  · unfold changed mark diff
    have :=hv.cont;fun_prop
  unfold changed mark diff
  linarith only [b (x+t • u),b (x-t • u)]

theorem exponent_mark (V:Cube n→ℝ) (u:Cube n) (c t:ℝ) (x:Cube n):
    2*exponent (changed V u c t) u 0 x =
      2*exponent V u 0 x+diff V x (t • u)+c*t^2:=by
  unfold exponent changed mark;ring

variable (hv:BoundedLog V) (u:Cube n) (t:ℝ)
include hv
theorem lower:
    Z (changed V u (quad u) t) u 0 ^2≤twoTilts V u t:=by
  apply integrated_mean (tilt_light hv u t) (tilt_light hv u (-t))
    (tilt_light (changed_bound hv u _ t) u 0) (t • u)
  intro x
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,
    exponent_mark,exponent_pair,pair_scale,quad_smul,diff]
  exact le_of_eq (by ring)

theorem upper (d:0≤δ) (e:δ≤1/8) (h:Curvature V δ):
    twoTilts V u t≤Z (changed V u (quad u*(1+24*δ^2)) t) u 0 ^2:=by
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (tilt_light (changed_bound hv u _ t) u 0)
  intro x y
  let p:Cube n:=fun i=>(x i-y i)/2
  have hx:SlabPhoton.midpoint x y+p=x:=by ext;simp only [Pi.add_apply,SlabPhoton.midpoint,p];ring
  have hy:SlabPhoton.midpoint x y-p=y:=by ext;simp only [Pi.sub_apply,SlabPhoton.midpoint,p];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,exponent_mark]
  have a:=exponent_pair V u (SlabPhoton.midpoint x y) p t
  rw [hx,hy] at a
  rw [a]
  have b:=gaussian_correct h d e (SlabPhoton.midpoint x y) u p t
  unfold diff at b ⊢
  rw [hx,hy] at b
  linarith only [b]

end Source
end UV.HeatBulk

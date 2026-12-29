import UV.HeatBulkOptimize
import UV.HeatBulkPrice

/-! In the unweighted real Gaussian coordinates a diagonal cutoff price gives two different inverse comparisons mode by mode, without dropping the sampled multiplier. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def Anisotropic {I:Type} [Fintype I] (V:(I→ℝ)→ℝ) (p:I→ℝ):Prop:=
  ∀ x y,|V (x+y)+V (x-y)-2*V x|≤metric p y
variable (hv:BoundedLog V) (u:Cube n) {p:Cube n} (h:Anisotropic V p)

include hv h
theorem up (e:∀ i,p i<1) (t:ℝ):
    twoTilts V u t≤gauss V u (dual (lowerPrice p) u) t:=by
  rw [price]
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _))
  intro x y
  let r:Cube n:=fun i=>(x i-y i)/2
  have hx:SlabPhoton.midpoint x y+r=x:=by ext;simp only [Pi.add_apply,SlabPhoton.midpoint,r];ring
  have hy:SlabPhoton.midpoint x y-r=y:=by ext;simp only [Pi.sub_apply,SlabPhoton.midpoint,r];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have a:=exponent_pair V u (SlabPhoton.midpoint x y) r t
  have f:=(abs_le.mp (h (SlabPhoton.midpoint x y) r)).2
  rw [hx,hy] at a f
  have b:=optimized_price (p:=lowerPrice p) (fun i=>sub_pos.mpr (e i)) u r t
  rw [metric_sub] at b
  change 2*t*probe u r-(quad r-metric p r)≤_ at b
  linarith only [a,f,b]

theorem down (d:∀ i,0≤p i) (t:ℝ):
    gauss V u (dual (upperPrice p) u) t≤twoTilts V u t:=by
  rw [price]
  let r:=Source.optimum (upperPrice p) u t
  apply integrated_mean (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _)) r
  intro x
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have b:=attaining (p:=upperPrice p) (fun i=>add_pos_of_pos_of_nonneg one_pos (d i)) u t
  rw [metric_add] at b
  change 2*t*probe u r-(quad r+metric p r)=_ at b
  linarith only [exponent_pair V u x r t,(abs_le.mp (h x r)).1,b]

theorem cutoff (d:∀ i,0≤p i) (e:∀ i,p i<1):
    dual (upperPrice p) u≤connected V u ∧ connected V u≤dual (lowerPrice p) u:=by
  have z:=sq_pos_of_pos (Z_pos hv u 0)
  constructor
  · refine le_of_mul_le_mul_right (le_of_tendsto_of_tendsto' (quadratic V u _)
      (product_ratio hv u) fun t=>?_) z
    exact div_le_div_of_nonneg_right (sub_le_sub (down hv u h d _) le_rfl) (sq_nonneg _)
  refine le_of_mul_le_mul_right (le_of_tendsto_of_tendsto' (product_ratio hv u)
    (quadratic V u _) fun t=>?_) z
  exact div_le_div_of_nonneg_right (sub_le_sub (up hv u h e _) le_rfl) (sq_nonneg _)

end Source
end UV.HeatBulk

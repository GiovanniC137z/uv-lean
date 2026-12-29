import UV.CriticalWilsonPhase

/-! Uniform displacement control for the complete periodized Wilson variation. The shift is measured against the original width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)
open UV.RelativeSoft.Chord
open scoped RealInnerProductSpace
variable (i j:Fin 4) (u:UnitVector V)

def slopePrice:=price 1+price 3+price 2+price 0
theorem slope_price_pos : 0<slopePrice:=
  add_pos (add_pos (add_pos (price_pos _) (price_pos _)) (price_pos _)) (price_pos _)

variable {A:V→V} {Q S:ℝ} (g:Gradient σ A Q) (e:ℝ)
    (a:σ⁻¹≤S) (b:|e| * Q≤S)

include hs g a b in
theorem slope_bound (x v z:V) (k:Fin 4) (hz:‖v-z‖≤σ) :
    ‖entrySlope σ e A x v i j (osAxis k)‖≤slopePrice*S*shell σ z:=by
  have hp:0<S:=(inv_pos.mpr hs).trans_le a
  have h:=g x v k
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,chordPhase_norm,one_mul,chord_slope_size]
  have w:|e| * |slopeChord A x v (osAxis k)|≤S*(1+(‖v‖/σ)^2):=by
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg e)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  apply (add_le_add (mul_le_mul w (spin_size hs i j v) (norm_nonneg _) (by positivity))
    ((spin_slope_le hs i j (osAxis k) v).trans (mul_le_mul_of_nonneg_right a
      (add_nonneg (shape_pos hs _ _) (shape_pos hs _ _))))).trans
  have id:(1+(‖v‖/σ)^2)*shape σ v 1=shape σ v 1+shape σ v 3:=by unfold shape;ring
  rw [mul_assoc,id,←mul_add]
  have hsum:=add_le_add (add_le_add (shape_price hs hz 1) (shape_price hs hz 3))
    (add_le_add (shape_price hs hz 2) (shape_price hs hz 0))
  exact (mul_le_mul_of_nonneg_left hsum hp.le).trans_eq (by unfold slopePrice;ring)

include hs g a b in
theorem move_lift (ha:ContDiff ℝ ∞ A) (x z:V) (k:Fin 4) (t:ℝ) (ht:|t|≤σ):
    ‖liftedEntry σ e A x (z+step k t) i j - liftedEntry σ e A x z i j‖ ≤
      slopePrice*S * |t| * shell σ z:=by
  have hf:=lift_deriv hs i j (osAxis k) ha e x z
  have h (r:ℝ) (hr:r∈Metric.closedBall (0:ℝ) σ):
      ‖entrySlope σ e A x (z+r • (osAxis k).val) i j (osAxis k)‖≤slopePrice*S*shell σ z:=by
    apply slope_bound hs i j g e a b
    rw [add_sub_cancel_left,norm_smul,(osAxis k).property,mul_one]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hr
  have p:=(convex_closedBall (0:ℝ) σ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _=>(hf r).hasDerivWithinAt) h (Metric.mem_closedBall_self hs.le)
    (show t∈Metric.closedBall (0:ℝ) σ by simpa [Metric.mem_closedBall] using ht)
  simpa only [step,zero_smul,add_zero,sub_zero,Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using p


end UV.CriticalWilson

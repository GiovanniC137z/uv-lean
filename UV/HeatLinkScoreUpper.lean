import UV.HeatLinkScoreSharp
import UV.HeatBulkCentered

/-! Midpoint comparison at the sharp cost for log-gradient fluctuations. It works throughout the convexity regime. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ} (h : Curvature V δ)
variable (hv : BoundedLog V) (u : Cube n)

open Source
include h hv

theorem shifted_upper (d : 0 ≤ δ) (s : δ < 1) (t : ℝ) :
    twoTilts V u t ≤ Z (changed V u (quad u*(1+sharp δ)) t) u 0 ^ 2 := by
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (tilt_light (changed_bound hv u _ t) u 0)
  intro x y
  let p : Cube n := fun i => (x i-y i)/2
  have hx : SlabPhoton.midpoint x y + p = x := by ext;simp only [Pi.add_apply,SlabPhoton.midpoint,p];ring
  have hy : SlabPhoton.midpoint x y - p = y := by ext;simp only [Pi.sub_apply,SlabPhoton.midpoint,p];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,exponent_mark]
  have a := exponent_pair V u (SlabPhoton.midpoint x y) p t
  rw [hx,hy] at a
  rw [a]
  have b := comparison h d s (SlabPhoton.midpoint x y) u p t
  unfold diff at b ⊢
  rw [hx,hy] at b
  linarith only [b]

theorem excess (d : 0 ≤ δ) (s : δ < 1) {A : ℝ}
    (y : Tendsto (fun t => bill V u t / Z V u 0 / t^2) (𝓝[≠] (0:ℝ)) (𝓝 A)) :
    connected V u - quad u - A ≤ sharp δ * quad u := by
  have z := Z_pos hv u 0
  let c := quad u * (1+sharp δ)
  have f : Tendsto (fun t => bill V u t/t^2) (𝓝[≠] (0:ℝ)) (𝓝 (A*Z V u 0)) := by
    refine (y.mul_const _).congr fun t => ?_
    field_simp
  have g := le_of_tendsto_of_tendsto' ((root_limit hv u).sub f) (net_limit h hv u c)
    (fun t => by
      have b : root V u t ≤ changedMass V u c t :=
        le_of_sq_le_sq ((root_sq hv u t).trans_le (shifted_upper h hv u d s t))
          (Z_pos (changed_bound hv u _ _) u _).le
      unfold net quotient
      gcongr)
  apply le_of_mul_le_mul_right _ z
  unfold c at g
  linarith only [g]


end UV.HeatBulk.Score

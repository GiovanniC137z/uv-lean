import UV.HeatLinkDepthThreshold

/-! Sharp global saddle inequality for the open charged mode. Both powers and the heat lapse can be nonintegral. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



def scale (α p z : ℝ) := z^(p/(p+α))
def depth (α p A z : ℝ) := (p*A/α)^(1/(p+α))*z^(-1/(p+α))
def factor (α p A : ℝ) := (p*A/α)^(α/(p+α))
def cost (α p A : ℝ) := (1+α/p)*factor α p A

theorem scale_pos (α p : ℝ) (hz : 0<z) : 0<scale α p z := rpow_pos_of_pos hz _

theorem scale_increases (ha : 0<α) (hp : 0<p) : Tendsto (scale α p) atTop atTop :=
  tendsto_rpow_atTop (by positivity)

theorem depth_pos (ha : 0<α) (hp : 0<p) (hA : 0<A) (hz : 0<z) :
    0<depth α p A z := by unfold depth; positivity

theorem depth_decreases (ha : 0<α) (hp : 0<p) (A : ℝ) :
    Tendsto (depth α p A) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0<1/(p+α) by positivity)
  unfold depth
  simpa only [neg_div,mul_zero] using h.const_mul ((p*A/α)^(1/(p+α)))

theorem stationary (ha : 0<α) (hp : 0<p) (hA : 0<A) (hz : 0<z) :
    z*(depth α p A z)^α = scale α p z*factor α p A ∧
    A*(depth α p A z)^(-p) = scale α p z*factor α p A*(α/p) := by
  let k := p*A/α
  have hk : 0<k := by dsimp [k]; positivity
  unfold depth scale factor
  have hn : p+α ≠ 0 := by positivity
  rw [mul_rpow (rpow_nonneg hk.le _) (rpow_nonneg hz.le _),
    mul_rpow (rpow_nonneg hk.le _) (rpow_nonneg hz.le _),
    ←rpow_mul hk.le,←rpow_mul hz.le,←rpow_mul hk.le,←rpow_mul hz.le]
  rw [show (1/(p+α))*α=α/(p+α) by ring,show (-1/(p+α))*α=p/(p+α)-1 by field_simp; ring,
    show (1/(p+α))*(-p)=α/(p+α)-1 by field_simp; ring,show (-1/(p+α))*(-p)=p/(p+α) by ring,
    rpow_sub hz,rpow_sub hk,rpow_one,rpow_one]
  unfold k
  constructor <;> field_simp

theorem supporting (ha : 0<α) (hp : 0<p) (hr : 0<r) :
    1+α/p ≤ r^α+α/p*r^(-p) := by
  rw [rpow_def_of_pos hr,rpow_def_of_pos hr]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log r * -p)) (div_pos ha hp).le
  have he : α/p*(log r * -p + 1) = -(log r * α)+α/p := by field_simp
  linarith only [h,he,Real.add_one_le_exp (log r*α)]

theorem saddle (ha : 0<α) (hp : 0<p) (hA : 0<A) (hr : 0<r) (hz : 0<z) :
    scale α p z*cost α p A ≤ z*r^α+A*r^(-p) := by
  let t := depth α p A z
  have ht : 0<t := depth_pos ha hp hA hz
  have hf : 0<factor α p A := by unfold factor; positivity
  have h := mul_le_mul_of_nonneg_left (supporting ha hp (div_pos hr ht)) (mul_pos (scale_pos α p hz) hf).le
  obtain ⟨h1,h2⟩ := stationary ha hp hA hz
  change z*t^α=_ at h1
  change A*t^(-p)=_ at h2

  calc
    _ = scale α p z*factor α p A*(1+α/p) := by unfold cost; ring
    _ ≤ scale α p z*factor α p A*(r/t)^α+scale α p z*factor α p A*(α/p)*(r/t)^(-p) := by linarith only [h]
    _ = _ := by
      rw [←h2,←h1,div_rpow hr.le ht.le,div_rpow hr.le ht.le]
      field_simp

end UV.OpenRadial

import UV.RigidSpatialCurrentFourier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Rigid conserved current in the physical time and spatial coordinates
of the fixed sector plane. Subluminality enters the spectral estimates,
while conservation holds for every fixed velocity. -/
noncomputable section
namespace UV.RigidFinish
open UV.SectorPlane MeasureTheory Set Real Filter
open scoped RealInnerProductSpace

def rigidSource (a e:ℝ) (v:Spatial) (t:ℝ) (x:Spatial) : ℝ × Spatial :=
  (e*poissonDensity a (x-t • v)) • ((1:ℝ),v)

def divergence (j:Spatial → Spatial) (x:Spatial) : ℝ :=
  ∑ i:Fin 3, deriv (fun u:ℝ=>j (x+u • EuclideanSpace.single i 1) i) 0

def slope (a:ℝ) (z:Spatial) := -4*a/(π^2*(a^2+‖z‖^2)^3)

private theorem poisson_line {a:ℝ} (ha:0<a) {f:ℝ→Spatial} {v:Spatial} {t:ℝ}
    (hf:HasDerivAt f v t) :
    HasDerivAt (fun t=>poissonDensity a (f t)) (slope a (f t)*⟪f t,v⟫) t := by
  have h := (((hf.norm_sq.const_add (a^2)).pow 2).const_mul (π^2))
  have hh := (hasDerivAt_const t a).div h (show π^2*(a^2+‖f t‖^2)^2≠0 by positivity)
  convert hh using 1
  unfold slope
  dsimp
  field_simp
  ring

theorem current_time {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ) (x:Spatial) :
    HasDerivAt (fun u=>(rigidSource a e v u x).1)
      (-(e*slope a (x-t • v)*⟪x-t • v,v⟫)) t := by
  have h := poisson_line ha (((hasDerivAt_id' t).smul_const v).const_sub x)
  simpa [rigidSource,inner_neg_right,mul_assoc] using h.const_mul e

theorem current_divergence {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ) (x:Spatial) :
    divergence (fun y=>(rigidSource a e v t y).2) x =
      e*slope a (x-t • v)*⟪x-t • v,v⟫ := by
  unfold divergence
  rw [PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b:Spatial := EuclideanSpace.single i 1
  have h := poisson_line ha ((((hasDerivAt_id' (0:ℝ)).smul_const b).const_add x).sub_const (t • v))
  have g := ((h.const_mul e).mul_const (v i)).deriv
  simp only [one_smul,zero_smul,add_zero,b,EuclideanSpace.inner_single_right,
    one_mul,conj_trivial] at g
  simp only [rigidSource,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,g,RCLike.inner_apply,conj_trivial]
  ring

theorem rigid_continuity {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ) (x:Spatial) :
    deriv (fun u=>(rigidSource a e v u x).1) t +
      divergence (fun y=>(rigidSource a e v t y).2) x = 0 := by
  rw [(current_time ha e v t x).deriv,current_divergence ha,neg_add_cancel]

theorem rigid_total_charge {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ) :
    (∫ x,(rigidSource a e v t x).1) = e := by
  simp only [rigidSource,Prod.smul_fst,smul_eq_mul,mul_one]
  rw [integral_const_mul,integral_sub_right_eq_self (poissonDensity a) (t • v),
    (poisson_probability ha).2.2,mul_one]

/-- No prefactor in the forward transform. Multiplication by a test
component c gives the temporal component at c=1 and the spatial ones at
c=vᵢ. The time translation is kept as its exact phase. -/
theorem rigid_forward {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ) (k:Spatial) (c:ℝ) :
    (∫ x:Spatial,Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*
      ((c*(rigidSource a e v t x).1:ℝ):ℂ)) =
      ((c*e:ℝ):ℂ)*Complex.exp (-((t*⟪v,k⟫:ℝ):ℂ)*Complex.I)*(exp (-a*‖k‖):ℂ) := by
  rw [←poisson_forward ha k,←integral_const_mul]
  refine (integral_add_right_eq_self (μ:=volume) (fun x:Spatial=>
    Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*((c*(rigidSource a e v t x).1:ℝ):ℂ)) (t • v)).symm.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [rigidSource,Prod.smul_fst,smul_eq_mul,mul_one,add_sub_cancel_right,inner_add_left,
    real_inner_smul_left,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]
  push_cast
  ring

end UV.RigidFinish

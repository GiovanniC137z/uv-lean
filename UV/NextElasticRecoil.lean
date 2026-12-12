import UV.LateFinishRecoil
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Exact angular densities after the boost y=γ(t+vau).
The complementary ordering has B−y in place of B+y. -/
noncomputable section
namespace UV.Elastic
open Real MeasureTheory Set

def radius (t y : ℝ) := √(2*t+y^2)
def b (g t y : ℝ) := 1+y/g-t/(2*g^2)
def longitudinal (g t y : ℝ) := b g t y / radius t y ^ 2
def transverse (g t y : ℝ) :=
  (t-1)/(g^2*radius t y ^ 2) + 2*t*b g t y / radius t y ^ 4
def gain (g t y : ℝ) := transverse g t y * (radius t y / (radius t y+y))

theorem radius_gt {t : ℝ} (ht : 0<t) (y : ℝ) : |y| < radius t y := by
  unfold radius
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem radius_sq {t : ℝ} (ht : 0<t) (y : ℝ) : radius t y ^ 2=2*t+y^2 :=
  sq_sqrt (by positivity)

/-- The phase factor (γ+y)/γ multiplies both spin sums. J₀ is the
density projection and M the mostly-minus invariant contraction. -/
theorem densities {g t y : ℝ} (hg : 0<g) (ht : 0<t) (hx : 0<g+y) :
    let J₀ := 1-t/(2*g*(g+y))
    let M := (1-t)/(g*(g+y))
    let J₂ := -M+(2*t/radius t y^2)*J₀
    (g+y)/g*J₀/radius t y^2 = longitudinal g t y ∧
    (g+y)/g*J₂/radius t y^2 = transverse g t y := by
  have hr := (abs_nonneg y).trans_lt (radius_gt ht y)
  dsimp only [longitudinal,transverse,b]
  constructor <;> field_simp
  ring

def residual (g t y : ℝ) :=
  b g t y*y/radius t y^3 - (t-1)/(2*t*g^2)*(1-y/radius t y)

theorem recoil_difference {t : ℝ} (ht : 0<t) (g y : ℝ) (hg : 0<g) :
    longitudinal g t y - gain g t y = residual g t y := by
  have hr := radius_gt ht y
  have h0 := (abs_nonneg y).trans_lt hr
  have h1 : 0<radius t y+y := by linarith [neg_le_abs y]
  have e : radius t y/(radius t y+y) = radius t y*(radius t y-y)/(2*t) := by
    field_simp
    nlinarith [radius_sq ht y]
  rw [gain,e,longitudinal,transverse,residual]
  field_simp
  ring

def primitive (g t y : ℝ) :=
  -(1-t/(2*g^2))/radius t y +
    (arsinh (y/√(2*t))-y/radius t y)/g -
    (t-1)/(2*t*g^2)*(y-radius t y)

theorem recoil_primitive {t : ℝ} (ht : 0<t) (g y : ℝ) (hg : 0<g) :
    HasDerivAt (primitive g t) (residual g t y) y := by
  have hr := (abs_nonneg y).trans_lt (radius_gt ht y)
  have dr : HasDerivAt (radius t) (y/radius t y) y := by
    have h : HasDerivAt (fun u : ℝ => 2*t+u^2) (2*y) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_add (2*t)
    apply (h.sqrt (by positivity)).congr_deriv
    unfold radius
    field_simp
  have da : HasDerivAt (fun u : ℝ => arsinh (u/√(2*t))) (1/radius t y) y := by
    apply (((hasDerivAt_id' y).div_const (√(2*t))).arsinh).congr_deriv
    have er : 1+(y/√(2*t))^2=(2*t+y^2)/(2*t) := by
      rw [div_pow,sq_sqrt (by positivity)]
      field_simp
    unfold radius
    rw [smul_eq_mul,er,sqrt_div (by positivity)]
    field_simp
  apply ((((hasDerivAt_const y (-(1-t/(2*g^2)))).div dr hr.ne').add
    ((da.sub ((hasDerivAt_id' y).div dr hr.ne')).div_const g)).sub
    (((hasDerivAt_id' y).sub dr).const_mul ((t-1)/(2*t*g^2)))).congr_deriv
  unfold residual b
  field_simp
  ring

theorem angular_primitive {t : ℝ} (ht : 0<t) {g : ℝ} (hg : 0<g) (l r : ℝ) :
    (∫ y in l..r, longitudinal g t y - gain g t y) = primitive g t r - primitive g t l := by
  simp_rw [fun y => recoil_difference ht g y hg]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => recoil_primitive ht g y hg)
  apply ContinuousOn.intervalIntegrable
  intro y _
  apply ContinuousAt.continuousWithinAt
  have hr := (abs_nonneg y).trans_lt (radius_gt ht y)
  have hc : Continuous (radius t) := by unfold radius;fun_prop
  unfold residual b
  fun_prop (disch := positivity)


def width (t : ℝ) := √(t*(t+2))

theorem width_gt {t : ℝ} (ht : 0<t) : t<width t := by
  unfold width
  exact (sq_lt_sq₀ ht.le (by positivity)).mp (by rw [sq_sqrt (by positivity)];nlinarith)

theorem width_sq {t : ℝ} (ht : 0<t) : width t ^ 2=t*(t+2) := sq_sqrt (by positivity)

private theorem endpoint {t g s : ℝ} (ht : 0<t) (hg : 0<g)
    (hc : g^2-s^2=1) :
    radius t (g*t+s*width t) = g*width t+s*t := by
  have h : -g<s := by nlinarith [sq_nonneg (g+s)]
  apply (sq_eq_sq₀ ((abs_nonneg _).trans (radius_gt ht _).le)
    (show 0≤g*width t+s*t by nlinarith [mul_pos hg (sub_pos.mpr (width_gt ht))])).mp
  rw [radius_sq ht]
  linear_combination (t^2-width t^2)*hc - width_sq ht

def correction (t : ℝ) := 1+(t-1)*(width t-t)/t

def rawRecoil (z t : ℝ) :=
  ∫ y in (cosh z*t-sinh z*width t)..(cosh z*t+sinh z*width t),
    longitudinal (cosh z) t y - gain (cosh z) t y

set_option maxHeartbeats 800000 in
/-- The whole finite part simplifies to a boost-independent scalar
correction times v=tanh ζ. In particular no asymptotic expansion inside
the transferred integral is necessary. -/
theorem recoil_exact {t : ℝ} (ht : 0<t) (z : ℝ) :
    cosh z * rawRecoil z t = 2*z - tanh z * correction t := by
  let g := cosh z
  let s := sinh z
  let a := width t
  let r := g*t+s*a
  let l := g*t-s*a
  have hg : 0<g := cosh_pos _
  have hc : g^2-s^2=1 := cosh_sq_sub_sinh_sq _
  have ra : a^2=t*(t+2) := width_sq ht
  have r₀ : 0<radius t r := (abs_nonneg _).trans_lt (radius_gt ht _)
  have l₀ : 0<radius t l := (abs_nonneg _).trans_lt (radius_gt ht _)
  have p : radius t r = g*a + s*t := endpoint ht hg hc
  have m : radius t l = g*a - s*t := by
    simpa only [neg_mul,←sub_eq_add_neg] using
      (endpoint (s := -s) ht hg (by rwa [neg_sq]))
  have c : cosh (arsinh a)-1=t := by
    rw [cosh_arsinh,ra,show 1+t*(t+2)=(1+t)^2 by ring,sqrt_sq (by positivity)]
    ring
  have ha : 0<a := lt_trans ht (width_gt ht)
  have e : (arsinh (r/√(2*t))-arsinh (l/√(2*t)))/g = 2*z/g := by
    simpa only [c,sinh_arsinh] using
      (UV.LateFinish.recoil_log (arsinh_pos_iff.mpr ha) z)
  have hs := (div_left_inj' hg.ne').mp e
  have u : radius t r * radius t l = (2*g^2+t)*t := by
    rw [p,m]
    linear_combination g^2*ra + t^2*hc
  have id : r*radius t l-l*radius t r = 4*g*s*t := by
    rw [p,m]
    dsimp only [r,l]
    linear_combination 2*g*s*ra
  unfold rawRecoil
  rw [angular_primitive ht hg,tanh_eq_sinh_div_cosh]
  change g*(primitive g t r-primitive g t l)=2*z-s/g*correction t
  have d : r-radius t r-(l-radius t l)=2*s*(width t-t) := by
    rw [p,m]; unfold r l a; ring
  have b₁ : radius t r - radius t l = 2*s*t := by rw [p,m];ring
  have comb : g*(primitive g t r-primitive g t l) =
      g*(1-t/(2*g^2))*(radius t r-radius t l)/(radius t r*radius t l) +
      (arsinh (r/√(2*t))-arsinh (l/√(2*t))) -
      (r*radius t l-l*radius t r)/(radius t r*radius t l) -
      (t-1)/(2*t*g)*(r-radius t r-(l-radius t l)) := by
    unfold primitive
    field_simp
    ring
  rw [comb,id,b₁,u,d,hs]
  unfold correction
  field_simp
  ring

end UV.Elastic

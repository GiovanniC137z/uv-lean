import UV.ExtendOpticalAxialMeasure
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Radial change of variables at fixed solid angle and axial boost kinematics
for the positive constituent shell. -/
noncomputable section
namespace UV.MassNode
open Real Set MeasureTheory UV.SectorPlane
open scoped ENNReal InnerProductSpace

def a (t : ℝ) := √(t*(t+2))

theorem radius {t : ℝ} (ht : 0<t) : 0<a t ∧ a t^2=t*(t+2) :=
  ⟨sqrt_pos.mpr (by positivity),sq_sqrt (by positivity)⟩

theorem change {m : ℝ} (hm : 0<m) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2 / √(m^2+r^2)) * g r) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (m^2*a t)*g (m*a t) := by
  let f := fun t => m*a t
  have der (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      HasDerivAt f (m*(t+1)/a t) t := by
    have ht' : 0<t := ht
    have h := ((((hasDerivAt_id' t).mul ((hasDerivAt_id' t).add_const 2))).sqrt
      (by dsimp; positivity)).const_mul m
    convert h using 1
    dsimp [a]
    ring
  have inj : InjOn f (Ioi 0) := by
    intro x hx y hy e
    have eq := congrArg (· ^ 2) (mul_left_cancel₀ hm.ne' (show m*a x=m*a y from e))
    dsimp only at eq
    rw [(radius hx).2,(radius hy).2] at eq
    have hp : 0<x+y+2 := by linarith [show 0<x from hx,show 0<y from hy]
    apply mul_right_cancel₀ hp.ne'
    nlinarith
  have img : f '' Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos hm (radius ht).1
    · intro hr
      have hr' : 0<r := hr
      let t := √(1+(r/m)^2)-1
      have ht : 0<t := sub_pos.mpr (by
        apply (lt_sqrt (by norm_num)).mpr
        nlinarith [sq_pos_of_pos (div_pos hr' hm)])
      refine ⟨t,ht,?_⟩
      have ha := radius ht
      apply (sq_eq_sq₀ (mul_nonneg hm.le ha.1.le) hr'.le).mp
      rw [mul_pow,ha.2]
      have e : (t+1)^2=1+(r/m)^2 := by unfold t; rw [sub_add_cancel,sq_sqrt (by positivity)]
      rw [show t*(t+2)=(r/m)^2 from by nlinarith]
      field_simp
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t ht => (der t ht).hasDerivWithinAt) inj
    (fun r => ENNReal.ofReal (r^2 / √(m^2+r^2))*g r)
  rw [img] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0<t := ht
  obtain ⟨ha,ha2⟩ := radius ht'
  have e : √(m^2+f t^2)=m*(t+1) := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold f; rw [mul_pow,ha2]; ring
  dsimp only
  rw [e,←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),abs_of_pos (by positivity)]
  unfold f
  congr 2
  field_simp


theorem recoil {m t : ℝ} (hm : 0<m) (ht : 0<t) (z u : ℝ)
    (n : UnitVector Spatial) (q : Spatial) (hq : ⟪(n : Spatial), q⟫_ℝ = 0)
    (hs : ‖q‖^2+(m*a t*u)^2=(m*a t)^2) :
    let d := m^2+‖q‖^2
    let x := m*a t*u
    let p' := axialBoostCoordinate d z x • (n : Spatial)+q
    let p := (m*sinh z) • (n : Spatial)
    axialBoostFrequency d z x = cosh z*m*(1+t+tanh z*a t*u) ∧
    ‖p'-p‖^2 = m^2*(2*t+cosh z^2*(t+tanh z*a t*u)^2) := by
  dsimp only
  have hf : axialFrequency (m^2+‖q‖^2) (m*a t*u) = m*(1+t) := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [add_assoc,hs,mul_pow,(radius ht).2]
    ring
  have h : cosh z ≠ 0 := (cosh_pos z).ne'
  unfold axialBoostFrequency axialBoostCoordinate
  rw [hf,tanh_eq_sinh_div_cosh]
  constructor
  · field_simp
  rw [add_sub_right_comm,←sub_smul,norm_add_sq_real,norm_smul,n.property,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_smul_left,hq]
  have hs' := cosh_sq_sub_sinh_sq z
  rw [show ‖q‖^2=(m*a t)^2-(m*a t*u)^2 by linarith]
  have e : cosh z ^ 2 * (t + sinh z / cosh z * a t * u) ^ 2 =
      (cosh z*t+sinh z*a t*u)^2 := by
    rw [←mul_pow]; field_simp
  rw [e]
  linear_combination (m^2*a t^2*u^2-m^2*t^2) * hs' + m^2 * (radius ht).2

end UV.MassNode

import UV.PairPlaneGreen
import UV.GeneralContact

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

def moment (d : ℕ) (L : ℝ) (n : ℕ) (x : ℝ) := ∫ v, b d L v/(x+v)^n ∂dt

theorem moment_int (d n : ℕ) (hL : 0 < L) (hx : 0 < x) :
    Integrable (fun v => b d L v/(x+v)^n) dt := by
  apply ((b_int d hL).integrable.div_const (x^n)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  have hb := (b_range d L v).1
  rw [norm_div,Real.norm_of_nonneg hb,Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hb (by positivity)
    (pow_le_pow_left₀ hx.le (le_add_of_nonneg_right hv'.le) n)

theorem moment_deriv (d n : ℕ) (hL : 0 < L) (hx : 0 < x) :
    HasDerivAt (moment d L (n+1)) (-((n:ℝ)+1)*moment d L (n+2) x) x := by
  let f (y v : ℝ) := b d L v/(y+v)^(n+1)
  let g (y v : ℝ) := -((n:ℝ)+1)*(b d L v/(y+v)^(n+2))
  have hl (y : ℝ) (hy : y ∈ ball x (x/2)) : x/2 ≤ y := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hy
    linarith
  have hi : Integrable (fun v => ((n:ℝ)+1)*(b d L v/(x/2+v)^(n+2))) dt :=
    (moment_int d (n+2) hL (half_pos hx)).const_mul _
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) dt :=
    .of_forall (fun _ => by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
  have hg : AEStronglyMeasurable (g x) dt := by
    apply Measurable.aestronglyMeasurable; unfold g; fun_prop
  have hd : HasDerivAt (fun y => ∫ v, f y v ∂dt) (∫ v, g x v ∂dt) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (half_pos hx)
      hm (moment_int d _ hL hx) hg ?_ hi ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro y hy
      have hv' : 0 < v := hv
      have hy' := (half_pos hx).trans_le (hl y hy)
      have hb := (b_range d L v).1
      unfold g
      rw [norm_mul,norm_neg,Real.norm_of_nonneg (by positivity),norm_div,
        Real.norm_of_nonneg hb,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hb (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (hl y hy) v) _)) (by positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro y hy
    have hv' : 0 < v := hv
    have hy' := (half_pos hx).trans_le (hl y hy)
    have h := (hasDerivAt_const y (b d L v)).div
      (((hasDerivAt_id' y).add_const v).pow (n+1))
      (by change (y+v)^(n+1) ≠ 0; positivity)
    unfold f g
    convert h using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring
  unfold g at hd
  rw [integral_const_mul] at hd
  exact hd

theorem moment_limit (d n : ℕ) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun x => x^n*moment d L n (a+x)) atTop (𝓝 (mass d L)) := by
  rw [← b_mass d hL]
  let f (x v : ℝ) := (x/(a+x+v))^n*b d L v
  have he (x : ℝ) : x^n*moment d L n (a+x) = ∫ v, f x v ∂dt := by
    rw [moment,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    unfold f
    rw [div_pow]
    ring
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (b d L)
    (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold f; fun_prop) ?_
    (b_int d hL) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (b_range d L v).1]
    exact mul_le_of_le_one_left (b_range d L v).1
      (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  filter_upwards with v
  have ht : Tendsto (fun x => x/(a+x+v)) atTop (𝓝 1) := by
    have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (a+v)).const_add 1
    simp only [mul_zero,add_zero] at h
    have hinv := h.inv₀ one_ne_zero
    rw [inv_one] at hinv
    apply hinv.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [show 1+(a+v)*x⁻¹ = (a+x+v)/x by field_simp; ring,inv_div]
  simpa [f] using (ht.pow n).mul_const (b d L v)


theorem shifted_deriv (d : ℕ) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (fun r => Phi d L (a+r)) (-(1/2:ℝ)*moment d L 2 (a+x)) x := by
  have h := ((moment_deriv d 0 hL (add_pos_of_nonneg_of_pos ha hx)).comp x
    ((hasDerivAt_id' x).const_add a)).const_mul (1/2:ℝ)
  simpa [Function.comp_def,Phi,dt,moment,neg_mul] using h

theorem shifted_second (d : ℕ) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (fun r => -(1/2:ℝ)*moment d L 2 (a+r)) (moment d L 3 (a+x)) x := by
  have h := ((moment_deriv d 1 hL (add_pos_of_nonneg_of_pos ha hx)).comp x
    ((hasDerivAt_id' x).const_add a)).const_mul (-(1/2:ℝ))
  convert h using 1
  push_cast
  ring

theorem hessian_ray (d : ℕ) (hL : 0 < L) (m : ℝ)
    (e : SectorPlane.UnitVector DiracMomentum) (i j : Fin 4) :
    Tendsto (fun r : ℝ => r^4 *
      radialScalarHessian (fun u => Phi d L (m^2+u)) (r • e.val) i j) atTop
      (𝓝 (mass d L * (-(if i=j then 1 else 0)+4*e.val i*e.val j))) := by
  have h2 := (moment_limit d 2 hL (sq_nonneg m)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h3 := (moment_limit d 3 hL (sq_nonneg m)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h := (h2.neg.mul_const (if i=j then 1 else 0)).add
    (h3.mul_const (4*e.val i*e.val j))
  rw [show -mass d L*(if i=j then 1 else 0)+mass d L*(4*e.val i*e.val j) =
    mass d L * (-(if i=j then 1 else 0)+4*e.val i*e.val j) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he : ‖r • e.val‖ = r := by rw [norm_smul,e.property,mul_one,Real.norm_of_nonneg hr.le]
  rw [radialScalarHessian_eq (fun _ => shifted_deriv d hL (sq_nonneg m))
    (fun _ => shifted_second d hL (sq_nonneg m)) _ (by rw [he]; positivity),he]
  simp only [Function.comp_apply,PiLp.smul_apply,smul_eq_mul]
  ring

end UV.PairPlane

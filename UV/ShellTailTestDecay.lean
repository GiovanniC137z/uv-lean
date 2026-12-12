import UV.ShellTailTest

noncomputable section
namespace UV.ShellTailTest
open Real MeasureTheory Filter Set
open scoped Topology

theorem main_integral (a : ℝ) :
    (∫ v in Ioo (0:ℝ) 1, a * radial 1 a v) = (1-exp (-a))/2 := by
  have hd (v : ℝ) : HasDerivAt (fun v => exp (-(a*(1-v^2)))/2) (a*radial 1 a v) v := by
    convert ((((((hasDerivAt_id' v).pow 2).const_sub 1).const_mul a).neg).exp.div_const 2) using 1
    unfold radial
    norm_num
    ring
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (Continuous.intervalIntegrable (by unfold radial; fun_prop) _ _)]
  simp
  ring

def error (n : ℕ) (a v : ℝ) := a * (v^n-v) * exp (-(a*(1-v^2)))

theorem error_bound (n : ℕ) {a v : ℝ} (ha : 0 ≤ a) (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖error n a v‖ ≤ (n:ℝ)+1 := by
  have hp := hv.1
  have hu := hv.2
  have hl := one_add_mul_le_pow (show -2 ≤ v-1 by linarith) n
  rw [show 1+(v-1)=v by ring] at hl
  have hh := pow_le_one₀ hp.le hu.le (n := n)
  have hd : |v^n-v| ≤ (n+1:ℝ)*(1-v^2) := by
    have h : 1-v ≤ 1-v^2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (flip_pos hv).le]
  rw [error,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos (exp_pos _),
    Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hd ha).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (by positivity)

theorem error_limit (n : ℕ) :
    Tendsto (fun a => ∫ v in Ioo (0:ℝ) 1,error n a v) atTop (𝓝 0) := by
  have hd (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun a => error n a v) atTop (𝓝 0) := by
    have hp := flip_pos hv
    have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const hp)).mul_const ((v^n-v)/(1-v^2))
    rw [zero_mul] at ht
    apply ht.congr
    intro a
    simp only [Function.comp_def,id_eq,pow_one,error]
    field_simp
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := error n) (f := fun _ => 0)
    (fun _ => (n:ℝ)+1)
    (.of_forall fun _ => by unfold error; fun_prop)
    ((eventually_ge_atTop 0).mono fun _ ha =>
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hv => error_bound n ha hv)
    (integrable_const _) ((ae_restrict_mem measurableSet_Ioo).mono hd)
  simpa using h

theorem decay (n : ℕ) :
    Tendsto (fun a => a * ∫ x in Ioo (0:ℝ) 1,slice n a x) atTop (𝓝 (1/2)) := by
  have h := (error_limit n).add (((tendsto_const_nhds (x := (1:ℝ))).sub
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).div_const 2)
  rw [sub_zero,zero_add] at h
  apply h.congr
  intro a
  simp only [Function.comp_def, (sliced n a).2,←integral_const_mul]
  rw [←main_integral]
  have he : IntegrableOn (error n a) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by unfold error; fun_prop)).mono_set Ioo_subset_Icc_self
  have hr : IntegrableOn (fun v => a * radial 1 a v) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by unfold radial; fun_prop)).mono_set Ioo_subset_Icc_self
  rw [←integral_add he hr]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  unfold error radial
  ring

end UV.ShellTailTest

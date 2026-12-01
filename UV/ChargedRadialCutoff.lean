import UV.ChargedRadialLocalized
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth compact test functions approach each normalized classical
mode in mass and energy on the singular interval. The cutoff shrinks at
both ends and the cost of its derivative tends to zero. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped Topology ContDiff
namespace UV.ChargedBridge

def radialCutoff (n : ℕ) (r : ℝ) := smoothTransition ((n:ℝ)*(r*(1-r))-1)

theorem radial_cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (radialCutoff n) :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)) |>.sub contDiff_const)

theorem radial_cutoff_support (n : ℕ) : tsupport (radialCutoff n) ⊆ Ioo (0:ℝ) 1 := by
  have hclosed : IsClosed {r : ℝ | 1 ≤ (n:ℝ)*(r*(1-r))} := isClosed_le continuous_const (by fun_prop)
  apply (closure_minimal (t := {r : ℝ | 1 ≤ (n:ℝ)*(r*(1-r))}) ?_ hclosed).trans
  · intro r hr
    have hh : 0 < (n:ℝ)*(r*(1-r)) := lt_of_lt_of_le zero_lt_one hr
    have hw := pos_of_mul_pos_right hh (Nat.cast_nonneg n)
    constructor <;> by_contra! he
    · exact hw.not_ge (mul_nonpos_of_nonpos_of_nonneg he (by linarith))
    · exact hw.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · intro r hr
    change radialCutoff n r ≠ 0 at hr
    change 1 ≤ (n:ℝ)*(r*(1-r))
    by_contra! hn
    exact hr (smoothTransition.zero_of_nonpos (by linarith))

private theorem cutoff_flat (n : ℕ) {r : ℝ} (h : 2 < (n:ℝ)*(r*(1-r))) :
    radialCutoff n r = 1 ∧ deriv (radialCutoff n) r = 0 := by
  have H : radialCutoff n =ᶠ[𝓝 r] (fun _ => (1:ℝ)) := by
    have hh : Continuous (fun x : ℝ => (n:ℝ)*(x*(1-x))) := by fun_prop
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact smoothTransition.one_of_one_le (by change 2 < (n:ℝ)*(x*(1-x)) at hx; linarith)
  exact ⟨H.eq_of_nhds,by rw [H.deriv_eq,deriv_const]⟩

private theorem cutoff_eventual {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, radialCutoff n r = 1 ∧ deriv (radialCutoff n) r = 0 := by
  have hpos := mul_pos hr.1 (sub_pos.mpr hr.2)
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
  exact (H.eventually_gt_atTop 2).mono fun n hn => cutoff_flat n hn

theorem cutoff_gradient_bound_of_tent {u : ℝ→ℝ} {C : ℝ} (hC : 0≤C)
    (hb : ∀ r∈Icc (0:ℝ) 1, |u r|≤C*(r*(1-r))) :
    ∃ K ≥ (0:ℝ), ∀ n r, r ∈ Ioo (0:ℝ) 1 → |deriv (radialCutoff n) r * u r| ≤ K := by
  let s := smoothTransition
  have hc : ContDiff ℝ ∞ s := smoothTransition.contDiff
  have hD := (contDiff_infty_iff_deriv.mp hc).2.continuous
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) hD.abs.continuousOn
  let M := |deriv s z|
  refine ⟨2*M*C,by dsimp [M]; positivity,?_⟩
  intro n r hr
  by_cases hflat : 2 < (n:ℝ)*(r*(1-r))
  · rw [(cutoff_flat n hflat).2,zero_mul,abs_zero]; positivity
  · have hw := mul_pos hr.1 (sub_pos.mpr hr.2)
    let x := (n:ℝ)*(r*(1-r))-1
    have hx : x ∈ Icc (-1:ℝ) 1 := by
      dsimp [x]
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg n) hw.le]
    have dh : HasDerivAt (radialCutoff n) (deriv s x*((n:ℝ)*(1-2*r))) r := by
      have hi := ((((hasDerivAt_id r).mul ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r))).const_mul (n:ℝ)).sub_const 1)
      convert ((hc.differentiable (by simp) x).hasDerivAt.comp r hi) using 1
      dsimp [x]
      ring
    rw [dh.deriv]
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    have hlin : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩
    calc
      _ ≤ M*((n:ℝ)*1)*(C*(r*(1-r))) := by
        gcongr
        · exact hm hx
        · exact hb r ⟨hr.1.le,hr.2.le⟩
      _ = (M*C)*((n:ℝ)*(r*(1-r))) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hflat) (mul_nonneg (show 0 ≤ M from abs_nonneg _) hC)]

/-- The cutoff sequence converges in radial L²; its energies approach
the eigenvalue itself. The second limit includes the singular potential. -/
theorem cutoff_mode_limits {j E : ℝ} {u g : ℝ → ℝ} (h : NormalizedDirichletMode j E u g) :
    (∀ n, ContDiff ℝ ∞ (fun r => radialCutoff n r*u r) ∧
      tsupport (fun r => radialCutoff n r*u r) ⊆ Ioo (0:ℝ) 1) ∧
    Tendsto (fun n => ∫ r in Ioc (0:ℝ) 1, (radialCutoff n r*u r-u r)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => radialForm j (fun r => radialCutoff n r*u r)) atTop (𝓝 E) := by
  have htest (n : ℕ) := localized_mode_test h (radial_cutoff_smooth n) (radial_cutoff_support n)
  have hi := (h.cont.pow 2).integrableOn_Icc (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have hm := (h.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  have hcut (n : ℕ) (r : ℝ) : 0 ≤ radialCutoff n r ∧ radialCutoff n r ≤ 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have hmass : Tendsto (fun n => ∫ r in Ioc (0:ℝ) 1, (radialCutoff n r*u r)^2) atTop (𝓝 1) := by
    conv_rhs => rw [←h.normalized]
    refine tendsto_integral_of_dominated_convergence (fun r => u r^2) ?_ hi ?_ ?_
    · exact fun n => ((htest n).1.continuous.pow 2).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hcut n r).1 (hcut n r).2)
    · filter_upwards [hmem] with r hr
      exact tendsto_const_nhds.congr' ((cutoff_eventual hr).mono fun n hn => by simp only [hn.1,one_mul])
  have hdif : Tendsto (fun n => ∫ r in Ioc (0:ℝ) 1, (radialCutoff n r*u r-u r)^2) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂radialMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun r => u r^2) ?_ hi ?_ ?_
    · intro n
      exact (((htest n).1.continuous.aestronglyMeasurable.sub hm).pow 2)
    · intro n
      exact Filter.Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (sq_nonneg _),←sub_one_mul,mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg (hcut n r).1 (sub_nonneg.mpr (hcut n r).2)])
    · filter_upwards [hmem] with r hr
      exact tendsto_const_nhds.congr' ((cutoff_eventual hr).mono fun n hn => by simp [hn.1])
  obtain ⟨C,hC,hb⟩ := classical_boundary_tent h.cont h.zero h.one h.first h.second
  obtain ⟨K,hK,hbound⟩ := cutoff_gradient_bound_of_tent hC.le hb
  have dcost : Tendsto (fun n => ∫ r in Ioc (0:ℝ) 1, (deriv (radialCutoff n) r)^2*u r^2) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂radialMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K^2) ?_ (integrableOn_const (by simp [Real.volume_Ioc])) ?_ ?_
    · intro n
      exact ((contDiff_infty_iff_deriv.mp (radial_cutoff_smooth n)).2.continuous.pow 2).aestronglyMeasurable.mul (hm.pow 2)
    · intro n
      filter_upwards [hmem] with r hr
      rw [←mul_pow,Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound n r hr) 2
    · filter_upwards [hmem] with r hr
      exact tendsto_const_nhds.congr' ((cutoff_eventual hr).mono fun n hn => by simp [hn.2])
  refine ⟨htest,by simpa using hdif,?_⟩
  have hl := (hmass.const_mul E).add dcost
  simp only [integral_zero, mul_one, add_zero] at hl
  exact hl.congr fun n => (localized_mode_energy h (radial_cutoff_smooth n) (radial_cutoff_support n)).symm

end UV.ChargedBridge

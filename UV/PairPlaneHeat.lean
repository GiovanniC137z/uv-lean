import UV.PairPlaneDensity

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

abbrev pair (d : ℕ) := (law d).prod (law d)
def diff (L : ℝ) (p : Y d × Y d) := read L p.1-read L p.2
def sep (L : ℝ) (p : Y d × Y d) := ‖diff L p‖
def heat (L t : ℝ) (p : Y d × Y d) := exp (-(sep L p)^2/(4*t))
def W (d : ℕ) (L t : ℝ) := ∫ p, heat L t p ∂pair d

@[fun_prop] theorem diff_cont (d : ℕ) (L : ℝ) : Continuous (diff (d:=d) L) :=
  ((read_cont d L).comp continuous_fst).sub ((read_cont d L).comp continuous_snd)

theorem heat_int (d : ℕ) (L : ℝ) (ht : 0 < t) : Integrable (heat L t) (pair d) := by
  apply (integrable_const (1:ℝ)).mono' (by unfold heat sep; fun_prop)
  filter_upwards with p
  unfold heat
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

open ShellHeat in
theorem W_limit (d : ℕ) (hL : 0 < L) :
    Tendsto (fun t => W d L t/t) (𝓝[>] 0) (𝓝 (mass d L)) := by
  let μ := (law d).prod (volume (α:=P))
  let f (t : ℝ) (p : Y d × P) := density d L (read L p.1 + √t • p.2) * base p.2
  have H : Integrable (fun p : Y d × P => height d L * base p.2) μ :=
    (integrable_const _).mul_prod (base_int 2)
  have hb (t) : ∀ᵐ p ∂μ, ‖f t p‖ ≤ height d L * base p.2 := by
    filter_upwards with p
    have hw : 0 < base p.2 := exp_pos _
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (density_bounds d hL _).1,Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_right (density_bounds d hL _).2 hw.le
  have hc : Continuous (fun t => ∫ p, f t p ∂μ) := by
    have hd := density_cont d L
    have hr := read_cont d L
    exact continuous_of_dominated (F:=f) (fun _ => by unfold f base; fun_prop) hb H
      (ae_of_all _ (fun p => by unfold f; fun_prop))
  have eq0 : (∫ p, f 0 p ∂μ) = mass d L := by
    simp only [f,μ,sqrt_zero,zero_smul,add_zero]
    rw [integral_prod_mul (fun y => density d L (read L y)) base,base_integral,
      density_law d hL (density_cont d L),← density_sq d hL]
    simp only [sq]
    norm_num [massG,N]
    ring
  rw [← eq0]
  apply (hc.continuousAt.continuousWithinAt.tendsto (s:=Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hd := density_cont d L
  have hr := read_cont d L
  have hi : Integrable (f t) μ := H.mono' (by unfold f base; fun_prop) (hb t)
  unfold W
  rw [integral_prod _ hi,integral_prod_symm _ (heat_int d L ht'),←integral_div]
  apply integral_congr_ae
  filter_upwards with y
  unfold f heat sep diff
  rw [← gaussian_rescale (sqrt_pos.mpr ht') (density d L) (read L y),sq_sqrt ht'.le,
    density_law d hL (f:=fun z => exp (-‖z-read L y‖^2/(4*t))) (by fun_prop),← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  norm_num [G,N,Real.rpow_neg ht'.le]
  ring

end UV.PairPlane

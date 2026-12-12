import UV.SpinorSpectralCell

/-! Comparison with the positive telescoping density gives a uniform bound
for the infinite Landau sum. The tail is controlled before taking the limit. -/
noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real
open scoped Topology ContDiff

def gap (h z : ℝ) := 1/z-1/(z+h)
variable {u h z : ℝ} {f : ℝ → ℝ}

theorem gap_pos (hh : 0<h) (hz : 0<z) : 0 < gap h z :=
  sub_pos.mpr (one_div_lt_one_div_of_lt hz (by linarith))

theorem drift (u : ℝ) (hh : 0<h) : Tendsto (fun n : ℕ => u+n*h) atTop atTop :=
  tendsto_atTop_add_const_left _ u (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

theorem gap_sum (hu : 0<u) (hh : 0<h) :
    HasSum (fun n : ℕ => gap h (u+n*h)) (1/u) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (gap_pos hh (by positivity)).le)]
  have l := (tendsto_inv_atTop_zero.comp (drift u hh)).const_sub (1/u)
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards with N
  have e := Finset.sum_range_sub' (fun i : ℕ => 1/(u+i*h)) N
  simpa [gap,add_mul,add_assoc,one_div] using e.symm

theorem gap_ratio (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hh : 0<h)
    (hs : Tendsto (fun x => x^2*deriv (deriv f) x) atTop (𝓝 (-1))) :
    Tendsto (fun z => cell f h z/gap h z) atTop (𝓝 (-(h^2/12))) := by
  have g : Tendsto (fun z => z^2*gap h z) atTop (𝓝 h) := by
    have l := (ratio h).const_mul h
    rw [mul_one] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    unfold gap
    field_simp
    ring
  have l := (cell_limit hf hh hs).div g hh.ne'
  rw [show -(h^3/12)/h = -(h^2/12) by field_simp] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact mul_div_mul_left _ _ (by positivity : z^2 ≠ 0)

theorem cell_summable (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hh : 0<h)
    (hs : Tendsto (fun x => x^2*deriv (deriv f) x) atTop (𝓝 (-1))) (hu : 0<u) :
    Summable (fun n : ℕ => cell f h (u+n*h)) := by
  let C := ‖-(h^2/12)‖+1
  have H := ((gap_ratio hf hh hs).comp (drift u hh)).norm.eventually
    (gt_mem_nhds (show ‖-(h^2/12)‖ < C by unfold C; linarith))
  apply Summable.of_norm_bounded_eventually ((gap_sum hu hh).summable.mul_left C)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [H] with n hn
  have g := gap_pos hh (show 0 < u+n*h by positivity)
  simp only [Function.comp_apply,norm_div,Real.norm_of_nonneg g.le] at hn
  exact (div_lt_iff₀ g).mp hn |>.le

theorem landau_limit (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hh : 0<h)
    (hs : Tendsto (fun x => x^2*deriv (deriv f) x) atTop (𝓝 (-1))) :
    Tendsto (fun u => u * ∑' n : ℕ, cell f h (u+n*h)) atTop (𝓝 (-(h^2/12))) := by
  let c := -(h^2/12)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨A,hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (gap_ratio hf hh hs) (ε/2) (half_pos he))
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop (0:ℝ)] with u ha hu
  let w (n : ℕ) := gap h (u+n*h)
  have W : HasSum w (1/u) := gap_sum hu hh
  have F := cell_summable hf hh hs hu
  have b (n : ℕ) : ‖cell f h (u+n*h)-c*w n‖ ≤ ε/2*w n := by
    have g : 0 < w n := gap_pos hh (by positivity)
    have H : dist (cell f h (u+n*h)/w n) c < ε/2 := hA _ (ha.trans (by simp; positivity))
    rw [Real.dist_eq,div_sub' g.ne',abs_div,abs_of_pos g] at H
    rw [Real.norm_eq_abs,mul_comm c]
    exact ((div_lt_iff₀ g).mp H).le
  have H := (norm_tsum_le_tsum_norm (F.sub (W.summable.mul_left c)).norm).trans
    (((F.sub (W.summable.mul_left c)).norm).tsum_le_tsum b (W.summable.mul_left (ε/2)))
  rw [Summable.tsum_sub F (W.summable.mul_left c),tsum_mul_left,tsum_mul_left,W.tsum_eq] at H
  rw [dist_eq_norm,show u*(∑' n : ℕ, cell f h (u+n*h))- -(h^2/12) =
    u*((∑' n : ℕ, cell f h (u+n*h))-c*(1/u)) by rw [mul_sub,mul_left_comm u c, mul_one_div,div_self hu.ne',mul_one],
    norm_mul,Real.norm_of_nonneg hu.le]
  exact ((mul_le_mul_of_nonneg_left H hu.le).trans_eq
    (show u*(ε/2*(1/u)) = ε/2 by field_simp)).trans_lt (half_lt_self he)

theorem Data.magnetic {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}
    (D : Data μ a) {b : ℝ} (hb : 0<b) {B : ℝ} (hB : B ≠ 0) :
    (∀ u : ℝ, 0<u → Summable (fun n : ℕ => cell (weight μ a b) (2*|B|) (u+n*(2*|B|)))) ∧
    Tendsto (fun u => u * (-(1/(8*π^2)) *
      ∑' n : ℕ, cell (weight μ a b) (2*|B|) (u+n*(2*|B|)))) atTop (𝓝 (B^2/(24*π^2))) := by
  have h : 0 < 2*|B| := by positivity
  refine ⟨fun _ hu => cell_summable (D.smooth hb) h (D.slope_limits hb).2 hu,?_⟩
  have l := (landau_limit (D.smooth hb) h (D.slope_limits hb).2).const_mul (-(1/(8*π^2)))
  rw [show -(1/(8*π^2)) * -((2*|B|)^2/12) = B^2/(24*π^2) by
    rw [mul_pow,sq_abs]; ring] at l
  exact l.congr' (.of_forall fun _ => mul_left_comm _ _ _)

end UV.SpinorSpectral

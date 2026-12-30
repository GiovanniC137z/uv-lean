import UV.FermiCusp

/-! The signed short-length limits of the exponent. Multiplication
by the correct power matters when the leading term cancels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace UV.Length

def exponent (h c m s b θ l : ℝ) := -c*l + logTrace h l m θ - b/l^s

private theorem small {p : ℝ} (hp : 0 < p) : Tendsto (fun l : ℝ => l^p) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_rpow hp.ne'] using
    (continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt
      (s:=Ioi 0) |>.tendsto

private theorem remainder_zero {h m : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (c θ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun l : ℝ => l^n * (-c*l + (logTrace h l m θ - (c4 h/l^4-c2 h m/l^2))))
      (𝓝[>] 0) (𝓝 0) := by
  let E := fun l : ℝ => l^n * (|c| * l + (bulkError h m + l*windingConstant h))
  have he : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have t : Continuous E := by unfold E; fun_prop
    simpa only [E,zero_pow hn,zero_mul] using t.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have neg := he.neg
  rw [neg_zero] at neg
  have est : ∀ᶠ l in 𝓝[>] (0:ℝ), |l^n * (-c*l +
      (logTrace h l m θ - (c4 h/l^4-c2 h m/l^2)))| ≤ E l := by
    filter_upwards [self_mem_nhdsWithin] with l hl
    change 0 < l at hl
    rw [abs_mul,abs_of_pos (pow_pos hl n)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
      (uniform_expansion hh hl hm θ))) (by positivity)
    rw [abs_mul,abs_neg,abs_of_pos hl]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' neg he
    (est.mono fun _ hl => (abs_le.mp hl).1) (est.mono fun _ hl => (abs_le.mp hl).2)

theorem leading_limit {h m : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (c θ : ℝ) :
    Tendsto (fun l : ℝ => l^(4:ℝ) * (-c*l + logTrace h l m θ))
      (𝓝[>] 0) (𝓝 (c4 h)) := by
  have e := remainder_zero hh hm c θ (show (4:ℕ) ≠ 0 by decide)
  have f := (small (by norm_num : (0:ℝ) < 2)).const_mul (c2 h m)
  have t := (e.sub f).add_const (c4 h)
  rw [mul_zero,sub_zero,zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  simp only [show (4:ℝ) = ↑(4:ℕ) by norm_num,show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast]
  field_simp
  ring

theorem high_limit {h m s : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (hs : 4 < s) (c b θ : ℝ) :
    Tendsto (fun l : ℝ => l^s * exponent h c m s b θ l) (𝓝[>] 0) (𝓝 (-b)) := by
  have e := ((small (sub_pos.mpr hs)).mul (leading_limit hh hm c θ)).sub_const b
  rw [zero_mul,zero_sub] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  rw [exponent,←mul_assoc,←rpow_add hl,sub_add_cancel,mul_sub,
    mul_div_cancel₀ _ (rpow_pos_of_pos hl _).ne']

theorem low_limit {h m s : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (hs : s < 4) (c b θ : ℝ) :
    Tendsto (fun l : ℝ => l^(4:ℝ) * exponent h c m s b θ l) (𝓝[>] 0) (𝓝 (c4 h)) := by
  have e := (leading_limit hh hm c θ).sub ((small (sub_pos.mpr hs)).mul_const b)
  rw [zero_mul,sub_zero] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  rw [exponent,rpow_sub hl,mul_sub]
  ring

theorem four_limit {h m : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (c b θ : ℝ) :
    Tendsto (fun l : ℝ => l^(4:ℝ) * exponent h c m 4 b θ l) (𝓝[>] 0) (𝓝 (c4 h-b)) := by
  refine ((leading_limit hh hm c θ).sub_const b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  rw [exponent,mul_sub,mul_div_cancel₀ _ (rpow_pos_of_pos hl _).ne']

theorem next_limit {h m : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (c θ : ℝ) :
    Tendsto (fun l : ℝ => l^(2:ℝ) * exponent h c m 4 (c4 h) θ l)
      (𝓝[>] 0) (𝓝 (-c2 h m)) := by
  have e := (remainder_zero hh hm c θ (show (2:ℕ) ≠ 0 by decide)).sub_const (c2 h m)
  rw [zero_sub] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  change 0 < l at hl
  simp only [exponent,show (4:ℝ) = ↑(4:ℕ) by norm_num,show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast]
  field_simp
  ring

end UV.Length

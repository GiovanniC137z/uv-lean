import UV.ContinueSpectrumGreen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Asymptotics of the positive boundary/layer Green functions. The
image quotient at zero normal frequency is evaluated by a right-hand
limit. All finite-frequency expressions retain the common bulk branch. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace UV.RevisionSpectrum

/-- The conditional Dirichlet covariance at positive normal frequency. -/
def bulkImageTerm (β κ r r' : ℝ) : ℝ :=
  (exp (-|r-r'| *κ) - exp (-(r+r')*κ))/(2*β*κ)

private theorem bulk_layer_split (β b M₂ x r r' : ℝ) :
    continueBulkLayerGreen β b M₂ x r r' =
      exp (-(r+r')*sqrt (x+M₂))/(x+b+β*sqrt (x+M₂)) +
        bulkImageTerm β (sqrt (x+M₂)) r r' := rfl

theorem bulk_positive_depth_noise {β κ r : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hr : 0 < r) :
    0 < bulkImageTerm β κ r r := by
  unfold bulkImageTerm
  simp only [sub_self, abs_zero, neg_zero, zero_mul, exp_zero]
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))) (by positivity)

/-- The two coincident exponentials cancel to first order. At zero
normal frequency the limiting covariance is the half-line Brownian
Green kernel in its positive bulk normalization. -/
theorem bulk_image_zero_frequency {β : ℝ} (hβ : 0 < β) (r r' : ℝ) :
    Tendsto (fun κ => bulkImageTerm β κ r r') (𝓝[>] (0:ℝ)) (𝓝 (min r r'/β)) := by
  let a := -|r-r'|
  let b := -(r+r')
  have H (t : ℝ) : HasDerivAt (fun u : ℝ => exp (t*u)) t 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul t).exp
  have h := ((H a).sub (H b)).tendsto_slope_zero_right.div_const (2*β)
  have hm : a-b = 2*min r r' := by
    dsimp [a,b]
    rcases le_total r r' with he | he
    · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)]; ring
    · rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]; ring
  rw [hm,show 2*min r r'/(2*β)=min r r'/β by field_simp [hβ.ne']] at h
  refine h.congr fun κ => ?_
  simp [bulkImageTerm,a,b,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

/-- The full block at a strictly positive boundary mass has a finite
infrared limit when the spatial and normal gap both vanish. -/
theorem bulk_layer_zero_frequency {ι : Type*} {l : Filter ι} {x M₂ : ι → ℝ}
    {β b : ℝ} (hβ : 0 < β) (hb : 0 < b) (r r' : ℝ)
    (hx : Tendsto x l (𝓝 0))
    (hκ : Tendsto (fun i => sqrt (x i+M₂ i)) l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => continueBulkLayerGreen β b (M₂ i) (x i) r r') l
      (𝓝 (b⁻¹ + min r r'/β)) := by
  have hk := hκ.mono_right nhdsWithin_le_nhds
  have hn := (Real.continuous_exp.tendsto _).comp (hk.const_mul (-(r+r')))
  have hd := (hx.add_const b).add (hk.const_mul β)
  simp only [mul_zero,zero_add,add_zero,exp_zero] at hn hd
  simpa only [bulk_layer_split,one_div] using (hn.div hd hb.ne').add ((bulk_image_zero_frequency hβ r r').comp hκ)

/-- At zero boundary mass and zero bulk gap the boundary zero mode
diverges as the positive normal frequency approaches zero. -/
theorem bulk_massless_boundary_zero_mode {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun κ : ℝ => continueBulkLayerGreen β 0 0 (κ^2) 0 0) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun κ : ℝ => κ^2+β*κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (ht.pow 2).add (ht.const_mul β)
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hk : 0 < κ := hκ
      change 0 < κ^2 + β*κ
      positivity
  refine (tendsto_inv_nhdsGT_zero.comp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  simp [continueBulkLayerGreen,Real.sqrt_sq (show 0<κ from hκ).le]

private theorem bulk_sqrt_at_top : Tendsto sqrt atTop atTop := by
  change Tendsto (fun x : ℝ => sqrt x) atTop atTop
  simp only [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/2))

private theorem bulk_sqrt_ratio (M₂ : ℝ) (hM : 0 ≤ M₂) :
    Tendsto (fun x : ℝ => sqrt (x+M₂)/sqrt x) atTop (𝓝 1) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds (x := (1:ℝ)) |>.add (tendsto_const_nhds (x := M₂) |>.div_atTop tendsto_id))
  simp only [add_zero,sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change sqrt (1+M₂/x) = _
  rw [← Real.sqrt_div (by positivity),add_div,div_self hx.ne']

private theorem bulk_boundary_ratio (β b M₂ : ℝ) (hM : 0 ≤ M₂) :
    Tendsto (fun x : ℝ => x/(x+b+β*sqrt (x+M₂))) atTop (𝓝 1) := by
  have h₁ := (bulk_sqrt_ratio M₂ hM).div_atTop bulk_sqrt_at_top
  have h₁' : Tendsto (fun x : ℝ => sqrt (x+M₂)/x) atTop (𝓝 0) := by
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [div_div, ← sq, Real.sq_sqrt hx.le]
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_nhds (x := b) |>.div_atTop tendsto_id)
  have hd := h₂.add (h₁'.const_mul β)
  simp only [mul_zero,add_zero] at hd
  have hi := hd.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  rw [inv_one] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change (1 + b/x + β*(sqrt (x+M₂)/x))⁻¹ = _
  rw [show 1+b/x+β*(sqrt (x+M₂)/x) = (x+b+β*sqrt (x+M₂))/x by field_simp, inv_div]

/-- The boundary covariance has a unit leading spectral weight at large
Euclidean momentum even though the diagonal bulk block decays more slowly. -/
theorem bulk_boundary_large_momentum (β b M₂ : ℝ) (hM : 0 ≤ M₂) :
    Tendsto (fun x : ℝ => x*continueBulkLayerGreen β b M₂ x 0 0) atTop (𝓝 1) := by
  simpa [continueBulkLayerGreen,div_eq_mul_inv] using bulk_boundary_ratio β b M₂ hM

theorem bulk_layer_large_momentum {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (b M₂ : ℝ) (hM : 0 ≤ M₂) :
    Tendsto (fun x : ℝ => 2*β*sqrt x*continueBulkLayerGreen β b M₂ x r r) atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ => exp (-(r+r)*sqrt (x+M₂))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -(r+r) < 0)
      (bulk_sqrt_at_top.comp (tendsto_atTop_add_const_right atTop M₂ tendsto_id)))
  have hsmall := (bulk_boundary_ratio β b M₂ hM).div_atTop bulk_sqrt_at_top
  have hratio := (bulk_sqrt_ratio M₂ hM).inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have H := ((hsmall.mul hexp).const_mul (2*β)).add (hratio.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hexp))
  simp only [mul_zero,inv_one,sub_zero,mul_one,zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hxq := Real.sq_sqrt hx.le
  have hk : 0 < sqrt (x+M₂) := Real.sqrt_pos.mpr (by positivity)
  have hxs := Real.sqrt_pos.mpr hx
  simp only [continueBulkLayerGreen,sub_self,abs_zero,neg_zero,zero_mul,exp_zero,inv_div]
  have he : x / (x + b + β * sqrt (x+M₂))/sqrt x =
      sqrt x / (x + b + β * sqrt (x+M₂)) := by
    rw [div_right_comm, show x/sqrt x = sqrt x by rw [div_eq_iff hxs.ne',←sq,hxq]]
  rw [he]
  field_simp

/-- Strong bulk stiffness suppresses the noise and the boundary covariance
at fixed positive normal frequency. -/
theorem bulk_stiff_limit {κ : ℝ} (hκ : 0 < κ) (x b r r' : ℝ) :
    Tendsto (fun β : ℝ => bulkImageTerm β κ r r') atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => (x+b+β*κ)⁻¹) atTop (𝓝 0) := by
  have h := Tendsto.atTop_mul_const hκ (tendsto_id (α := ℝ) (x := atTop))
  constructor
  · unfold bulkImageTerm
    simpa only [mul_assoc] using (tendsto_const_nhds (x := exp (-|r-r'| *κ) - exp (-(r+r')*κ))).div_atTop (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) h)
  · exact (tendsto_atTop_add_const_left atTop (x+b) h).inv_tendsto_atTop

end UV.RevisionSpectrum

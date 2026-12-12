import UV.RadialWardCosine
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-! The logarithmic slope bound is needed only on the tail. At a
perpendicular direction the two radii differ by o(1), jointly in the
radius and direction. Thus the cosh term loses its quadratic part. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

def TailSlope (U : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, DifferentiableAt ℝ U x ∧ |x * deriv U x| ≤ C

variable {ι : Type*} {L : Filter ι} {r x y u : ι → ℝ}

theorem slope_error {U : ℝ → ℝ} (hs : TailSlope U) (hr : Tendsto r L atTop)
    (hx : Tendsto (fun i => x i / r i) L (𝓝 1)) (hy : Tendsto (fun i => y i / r i) L (𝓝 1))
    (hd : Tendsto (fun i => y i - x i) L (𝓝 0)) :
    Tendsto (fun i => r i * (U (y i) - U (x i))) L (𝓝 0) := by
  obtain ⟨C,h⟩ := hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  have hb : Tendsto (fun i => 2*C*‖y i-x i‖) L (𝓝 0) := by
    simpa using hd.norm.const_mul (2*C)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hr.eventually (eventually_ge_atTop (2*R)),
    hx.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    hy.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i hi hiR hix hiy
  have hbnd : ∀ z ∈ Ici (r i/2), DifferentiableAt ℝ U z ∧ ‖deriv U z‖ ≤ 2*C/r i := by
    intro z hz
    change r i/2 ≤ z at hz
    obtain ⟨hdz,hz'⟩ := hR z (by linarith)
    rw [abs_mul,abs_of_pos (by linarith : 0 < z)] at hz'
    rw [Real.norm_eq_abs,le_div_iff₀ hi]
    exact ⟨hdz,by nlinarith [mul_le_mul_of_nonneg_right hz (abs_nonneg (deriv U z))]⟩
  have hn := (convex_Ici (𝕜 := ℝ) (r i/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hbnd z hz).1) (fun z hz => (hbnd z hz).2)
    (show x i ∈ Ici (r i/2) from by
      change r i/2 ≤ x i
      linarith [(lt_div_iff₀ hi).mp (show 1/2 < x i/r i from hix)])
    (show y i ∈ Ici (r i/2) from by
      change r i/2 ≤ y i
      linarith [(lt_div_iff₀ hi).mp (show 1/2 < y i/r i from hiy)])
  rw [norm_mul, Real.norm_of_nonneg hi.le]
  refine (mul_le_mul_of_nonneg_left hn hi.le).trans_eq ?_
  field_simp

theorem cosh_error (hr : Tendsto r L atTop)
    (h : Tendsto (fun i => r i * u i) L (𝓝 0)) :
    Tendsto (fun i => r i ^ 2 * (cosh (u i) - 1)) L (𝓝 0) := by
  have hu : Tendsto u L (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp hr).mul h
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    exact inv_mul_cancel_left₀ hi.ne' _
  have he := ((continuousAt_dslope_same.mpr (Real.differentiableAt_exp (x := 0))).tendsto.comp hu)
  have hq := ((h.mul he).pow 2).div ((hu.rexp).const_mul 2) (by norm_num : 2 * exp 0 ≠ 0)
  simp only [zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div] at hq
  refine hq.congr fun i => ?_
  have heq : u i * dslope Real.exp 0 (u i) = exp (u i) - 1 := by
    simpa using sub_smul_dslope Real.exp 0 (u i)
  change (r i * u i * dslope Real.exp 0 (u i))^2 / (2*exp (u i)) = _
  rw [mul_assoc,heq,cosh_eq,exp_neg]
  field_simp
  ring

end UV.SectorPlane.RadialWard

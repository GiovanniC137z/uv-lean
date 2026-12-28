import UV.ParityAnalyticDispersion
import UV.ParityFinishOptical

/-! A dilation by a strictly interior Feynman fraction. Its Jacobian
cancels the scale in the resolvent. The transverse Hessian retains
one copy of h. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem dilate_transform (b : ℝ → ℝ) (x z : ℂ) {h : ℝ} (hh : 0<h) :
    transform b (h*x) (h*z)=transform (fun v => b (h*v)) x z := by
  have he : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have hchange := integral_comp_mul_left_Ioi (resolvent b (h*z) (h*x)) 0 hh
  rw [mul_zero,Complex.real_smul,Complex.ofReal_inv] at hchange
  unfold transform
  rw [←mul_inv_cancel_left₀ he (∫ v in Ioi (0:ℝ),resolvent b (h*z) (h*x) v),
    ←hchange,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [resolvent,Complex.ofReal_mul,←mul_add,mul_inv]
  field_simp
  ring

def layer (b : ℝ → ℝ) (u v : ℝ) := parityFeynman u*b (parityFeynman u*v)
def panel (b : ℝ → ℝ) (a z : ℂ) (u : ℝ) := transform (layer b u) a z

theorem panel_scale (b : ℝ → ℝ) (a z : ℂ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    panel b a z u=parityFeynman u*
      transform b (parityFeynman u*a) (parityFeynman u*z) := by
  rw [dilate_transform b a z (parity_feynman_bounds hu).1,panel,transform,transform,
    ←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun v => by simp [resolvent,layer,mul_assoc]

variable {b : ℝ → ℝ} {M D E : ℝ} {a z : ℂ}

theorem layer_bound (hb : ∀ v,|b v|≤M) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (v : ℝ) :
    |layer b u v|≤M := by
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
  rw [layer,abs_mul,abs_of_pos hh]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hb _)

theorem layer_measurable (hb : Measurable b) (u : ℝ) : Measurable (layer b u) := by
  unfold layer; fun_prop

theorem panel_bound (hb : ∀ v,|b v|≤M) (ha : Guard a D) (hz : Guard z E)
    {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioi (0:ℝ)) :
    ‖resolvent (layer b u) z a v‖≤cauchy v*(M*(E*D)*‖a-z‖) := by
  rw [resolvent_pair _ hz ha hv,norm_mul]
  exact (mul_le_mul_of_nonneg_left (pair_bound (layer_bound hb hu) hz ha hv)
    (norm_nonneg _)).trans_eq (by ring)

end UV.ParityFinish

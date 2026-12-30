import UV.FermiLengthTrace

/-! A uniform signed remainder for the two-term determinant expansion.
The massless case retains an O(l) bound. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def c4 (h : ℝ) := 3*h^4*eta 5/(4*π^2)
def c2 (h m : ℝ) := h^4*m^2*eta 3/(8*π^2)
def windingConstant (h : ℝ) := ∫ t in Ioi (0:ℝ), errorBound h t
def bulkError (h m : ℝ) := volumeFactor h*m^4*log 2/2

theorem leading_pos {h : ℝ} (hh : 0 < h) : 0 < c4 h := by
  have he : 0 < eta 5 := eta_positive 3
  unfold c4
  positivity

theorem mass_pos {h m : ℝ} (hh : 0 < h) (hm : 0 < m) : 0 < c2 h m := by
  have he : 0 < eta 3 := eta_positive 1
  unfold c2
  positivity

theorem log_decomposition {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 ≤ m) (θ : ℝ) :
    logTrace h l m θ =
      volumeFactor h*(2/l^4)*radial (l*m) + ∫ t in Ioi (0:ℝ), remainder h l m θ t := by
  unfold logTrace
  rw [(spectral_trace hh hl m θ).tsum_eq,heat_split]
  simp only [Pi.add_apply]
  rw [integral_add
    ((zero_int hl m).const_mul _) (remainder_int hh hl m θ),integral_const_mul,
    zero_winding hl hm]
  field_simp

theorem winding_bound {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (m θ : ℝ) :
    |∫ t in Ioi (0:ℝ), remainder h l m θ t| ≤ l*windingConstant h := by
  unfold windingConstant
  rw [← integral_const_mul,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (remainder_int hh hl m θ).norm ((error_int hh).const_mul l) ?_)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => remainder_bound hh hl ht m θ

theorem uniform_expansion {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 ≤ m) (θ : ℝ) :
    |logTrace h l m θ - (c4 h/l^4-c2 h m/l^2)| ≤ bulkError h m + l*windingConstant h := by
  let b := volumeFactor h*(2/l^4)
  have hb : 0 < b := by unfold b volumeFactor; positivity
  have hc : c4 h/l^4-c2 h m/l^2 = b*(6*eta 5-(l*m)^2*eta 3) := by
    unfold c4 c2 b volumeFactor
    field_simp; ring
  have hr := radial_error (mul_nonneg hl.le hm)
  rw [log_decomposition hh hl hm,hc,add_sub_right_comm,←mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ (winding_bound hh hl m θ))
  rw [abs_mul,abs_of_pos hb,abs_of_nonneg hr.1]
  refine (mul_le_mul_of_nonneg_left hr.2 hb.le).trans_eq ?_
  unfold b bulkError
  field_simp
  ring

theorem zero_mass_expansion {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (θ : ℝ) :
    |logTrace h l 0 θ - c4 h/l^4| ≤ l*windingConstant h := by
  simpa [c2,bulkError] using uniform_expansion hh hl (le_refl (0:ℝ)) θ

end UV.Length

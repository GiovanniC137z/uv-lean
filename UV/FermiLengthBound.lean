import UV.FermiLengthWinding
import UV.FermiLengthZero

/-! Integrable envelopes for each nonzero winding and for their joint
contribution. In particular no positive mass is needed for the value. -/
noncomputable section
open Set Real MeasureTheory Filter
open UV.SewnScalar (w w_pos w_integrable)
open scoped Topology
namespace UV.Length

def A (h : ℝ) := volumeFactor h/(2*√π)
def seq (h l m θ : ℝ) (n : Grid) (t : ℝ) :=
  density l t * exp (-m^2*t) * (volumeFactor h/t^2 * wind h t θ n)

def weight (b m t : ℝ) := t^(-(7/2):ℝ) * exp (-m^2*t-b/(4*t))
def errorBound (h t : ℝ) := A h * shell h *
  (weight (h^2/2) 0 t + w (3/2) (h^2/4) 1 0 t)

def remainder (h l m θ t : ℝ) :=
  density l t*exp (-m^2*t)*(trace h t θ - volumeFactor h/t^2)

theorem A_positive {h : ℝ} (hh : 0 < h) : 0 < A h := by
  unfold A volumeFactor; positivity

theorem weight_int {b : ℝ} (hb : 0 < b) (m : ℝ) : IntegrableOn (weight b m) (Ioi 0) := by
  refine (w_integrable (half_pos hb) one_ne_zero (by norm_num : (1:ℝ) < 7/2) m).congr_fun
    (fun t _ => ?_) measurableSet_Ioi
  unfold weight w; ring_nf

theorem error_int {h : ℝ} (hh : 0 < h) : IntegrableOn (errorBound h) (Ioi 0) :=
  ((weight_int (by positivity : 0 < h^2/2) 0).add
    (w_integrable (by positivity : 0 < h^2/4) one_ne_zero
      (by norm_num : (1:ℝ)<3/2) 0)).const_mul _

theorem weight_identity {t : ℝ} (ht : 0 < t) (b m : ℝ) :
    weight b m t = t^(-(3/2):ℝ)/t^2 * exp (-m^2*t) * exp (-b/(4*t)) := by
  unfold weight
  rw [show (-(7/2):ℝ) = -(3/2)-↑(2:ℕ) by norm_num,rpow_sub ht,rpow_natCast,
    sub_eq_add_neg,exp_add]
  simp only [neg_div]; ring

theorem density_prefactor {l t : ℝ} (hl : 0 < l) (ht : 0 < t) :
    density l t ≤ prefactor l t :=
  (density_bound hl ht).2.trans (mul_le_of_le_one_right (by unfold prefactor; positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))))

theorem sequence_bound {h l t : ℝ} (hh : 0 < h) (hl : 0 < l) (ht : 0 < t)
    (m θ : ℝ) (n : Grid) :
    ‖seq h l m θ n t‖ ≤ l*A h*weight (h^2*sq n) m t := by
  have hv : 0 < volumeFactor h := by unfold volumeFactor; positivity
  have hg : ‖wind h t θ n‖ ≤ amplitude h t n := by
    rw [wind,amplitude,norm_mul,norm_of_nonneg (exp_pos _).le,norm_eq_abs]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  rw [seq,norm_mul,norm_of_nonneg (mul_nonneg (density_bound hl ht).1 (exp_pos _).le),
    norm_mul,norm_of_nonneg (by positivity : 0 ≤ volumeFactor h/t^2)]
  have W := mul_le_mul
    (mul_le_mul_of_nonneg_right (density_prefactor hl ht) (exp_pos (-m^2*t)).le)
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ volumeFactor h/t^2))
    (by positivity) (by unfold prefactor; positivity)
  refine W.trans_eq ?_
  rw [weight_identity ht]
  unfold amplitude prefactor A
  rw [show -h^2/(4*t)*sq n = -(h^2*sq n)/(4*t) by ring]
  ring

theorem winding_integral {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (m θ : ℝ)
    {n : Grid} (hn : n ≠ 0) :
    IntegrableOn (seq h l m θ n) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), ‖seq h l m θ n t‖) ≤
      l*A h * ∫ t in Ioi (0:ℝ), t^(-(7/2):ℝ)*exp (-m^2*t-h^2*sq n/(4*t)) := by
  have hs : 0 < sq n := zero_lt_one.trans_le (gap hn)
  have he := (weight_int (mul_pos (sq_pos_of_pos hh) hs) m).const_mul (l*A h)
  have hq : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖seq h l m θ n t‖ ≤ l*A h*weight (h^2*sq n) m t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => sequence_bound hh hl ht m θ n
  have hi : IntegrableOn (seq h l m θ n) (Ioi 0) :=
    he.mono' (((measurable_density hl).mul (show Measurable (fun t : ℝ => exp (-m^2*t))
      by fun_prop).aestronglyMeasurable).mul (show Measurable
        (fun t => volumeFactor h/t^2 * wind h t θ n)
          by unfold wind amplitude; fun_prop).aestronglyMeasurable) hq
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi.norm he hq

theorem remainder_bound {h l t : ℝ} (hh : 0 < h) (hl : 0 < l) (ht : 0 < t) (m θ : ℝ) :
    ‖remainder h l m θ t‖ ≤ l*errorBound h t := by
  have h0 := (density_bound hl ht).1
  have h1 := density_prefactor hl ht
  have hv : 0 < volumeFactor h := by unfold volumeFactor; positivity
  have h2 := mul_le_of_le_one_right h0 (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg m)) ht.le))
  rw [remainder,norm_mul,norm_of_nonneg (mul_nonneg h0 (exp_pos _).le),norm_eq_abs]
  refine (mul_le_mul (h2.trans h1) (trace_error hh ht θ) (abs_nonneg _)
    (by unfold prefactor; positivity)).trans_eq ?_
  unfold errorBound A prefactor
  rw [weight_identity ht]
  unfold w
  rw [show -(h^2/4)*1^2/(2*t)-0^2*t = -h^2/(8*t) by ring,
    show -(h^2/2)/(4*t) = -h^2/(8*t) by ring]
  rw [show -(0:ℝ)^2*t = 0 by ring,exp_zero]
  field_simp

end UV.Length

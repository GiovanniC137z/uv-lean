import UV.ContinueNormalLegProfile
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Absolute spatial mass of the A4-filtered Maxwell covariance on a fixed plane. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

abbrev K := EuclideanSpace ℝ (Fin 3)
def axis (L r : ℝ) : WilsonBallSpace (Fin 248) := EuclideanSpace.single 0 (L*r)
def h (L r : ℝ) := ‖normalShellCharacteristic (axis L r)‖
def w (L r : ℝ) := h L r^2/(2*r*(2*π)^3)
def C (L : ℝ) := ∫ k : K, w L ‖k‖

theorem h_cont (L : ℝ) : Continuous (h L) := by
  apply (normal_shell_characteristic_continuous.comp _).norm
  have he : axis L = fun r => (L*r) • (EuclideanSpace.single 0 (1:ℝ) : WilsonBallSpace (Fin 248)) := by
    ext r i
    by_cases hi : i = 0 <;> simp [axis,EuclideanSpace.single_apply,hi]
  rw [he]
  exact (continuous_const.mul continuous_id').smul continuous_const

theorem radial {L : ℝ} (hl : 0<L) :
    IntegrableOn (fun r => r * h L r^2) (Ioi 0) := by
  have hc : Continuous (fun r => r*h L r^2) := continuous_id'.mul ((h_cont L).pow _)
  obtain ⟨D,hD,hd⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  have hi := (integrableOn_Ioi_rpow_iff (show (0:ℝ)<1 by norm_num) (s:=(-3:ℝ))).mpr (by norm_num)
  have hh : IntegrableOn (fun r => r*h L r^2) (Ioi 1) := by
    refine (hi.const_mul (D^2/L^4)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0<r := lt_trans zero_lt_one hr
    have hu := hd (axis L r)
    rw [axis,EuclideanSpace.norm_single,Real.norm_of_nonneg (by positivity)] at hu
    have hx : h L r ≤ D / (L*r)^2 :=
      hu.trans (div_le_div_of_nonneg_left hD.le (by positivity) (by nlinarith [mul_pos hl hp]))
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hp.le).trans_eq ?_
    rw [Real.rpow_neg hp.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  exact ((hc.integrableOn_Icc (a:=0) (b:=1)).union hh).mono_set
    (fun r hr => by by_cases hr' : r ≤ 1; exact Or.inl ⟨le_of_lt hr,hr'⟩; exact Or.inr (lt_of_not_ge hr'))

theorem finite {L : ℝ} (hl : 0<L) :
    Integrable (fun k : K => w L ‖k‖) := by
  rw [integrable_fun_norm_addHaar (E:=K) volume (f:=w L)]
  simp only [K,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul]
  apply ((radial hl).div_const (2*(2*π)^3)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h0 : 0<r := hr
  unfold w
  field_simp

end UV.PhotonHalf

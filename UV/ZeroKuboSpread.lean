import UV.ZeroKuboCell
import UV.ExponentialTail

/-! One integrable radial majorant for every spatial period. Unfolding bounds a row by a full-cover integral independently of the volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

def fade (s : ℝ) (x : V) := Real.exp (-s*‖x‖)
def mass (s : ℝ) := ∫ x,fade s x
theorem mass_nonneg (s : ℝ) : 0≤mass s := integral_nonneg fun _ => (Real.exp_pos _).le
theorem fade_cont (s : ℝ) : Continuous (fade s) := by unfold fade;fun_prop
theorem fade_int {s : ℝ} (hs : 0<s) : Integrable (fade s) := by
  apply (integrable_fun_norm_addHaar (E:=V) volume (f:=fun r => Real.exp (-s*r))).mpr
  simpa only [V,OSFourSpace,finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,
    Real.rpow_natCast,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((3:ℕ):ℝ)) (by norm_num)
      (by norm_num) hs)

variable (b : Frame)
theorem sep_shift {s : ℝ} (hs : 0<s) (x : V) :
    Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) ∧
    (∫ y,Real.exp (-s*sep b x y) ∂cellVolume b) ≤ mass s := by
  have hm : Continuous (fun y => Real.exp (-s*sep b x y)) :=
    (continuous_const.mul ((sep_cont b).comp (continuous_const.prodMk continuous_id))).rexp
  have hi : Integrable (fun y => Real.exp (-s*sep b x y)) (cellVolume b) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sep_pos b x y))))
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mass_nonneg _)).mp
  rw [mass,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal (fade_int hs) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ←unfold_cell b _ (fade_cont s).measurable.ennreal_ofReal (-x)]
  apply lintegral_mono
  intro y
  obtain ⟨w,hw⟩ := short b x y
  apply le_trans _ (ENNReal.le_tsum _ w)
  simp only [hw,fade,sub_eq_add_neg,add_assoc,le_refl]

end UV.SlabPhoton.Periodic

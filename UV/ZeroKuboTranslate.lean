import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboSeries
import UV.ZeroKuboSideband

/-! An L² translation bound with a harmless absolute factor four. Both rotated real slots are included even for an asymmetric Fourier truncation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I] (k : I → MeanZeroMode) (Z : I → V)
def strength (k : I → MeanZeroMode) (Z : I → V) :=
  ∑ i,(latticeFrequency (k i)*‖Z i‖)^2

theorem power_le : vpower Z≤strength k Z := by
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
    (frequency_ge_one (k i))) _

def planePart (k : I → MeanZeroMode) (Z : I → V) (f : MeanZeroMode → ℝ) :=
  fun i => f (k i) • Z i

theorem rotated (R : ℝ) (d x : V) :
    diff (wave R k Z) x d =
      wave R k (planePart k Z (horizontal R d)) x +
        wave R (mate ∘ k) (planePart k Z (vertical R d)) x := by
  rw [diff,wave,wave,wave,wave,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [←sub_smul,sideband,planePart,Function.comp_apply,smul_smul,add_smul]
  rw [mul_comm (horizontal ..),mul_comm (vertical ..)]

theorem rotated_power {d : V} {f : MeanZeroMode → ℝ}
    (hf : ∀ i,|f i|≤latticeFrequency i*(‖d‖/R)) :
    vpower (planePart k Z f)≤(‖d‖/R)^2*strength k Z := by
  rw [vpower,strength,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [planePart,norm_smul,Real.norm_eq_abs,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (hf (k i)) (norm_nonneg _)).trans_eq (by ring)

theorem translation_price (hk : Function.Injective k) (d : V) :
    (∫ x,‖diff (wave R k Z) x d‖^2 ∂cellVolume (frame hr)) ≤
      4*vol hr*(‖d‖/R)^2*strength k Z := by
  let A := planePart k Z (horizontal R d)
  let B := planePart k Z (vertical R d)
  obtain ⟨ha,he⟩ := wave_integral hr k A hk
  obtain ⟨hb,hf⟩ := wave_integral hr (mate ∘ k) B (mate_injective.comp hk)
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    ((ha.add hb).const_mul 2) ?_)
  · simp only [Pi.add_def,integral_const_mul,integral_add ha hb,he,hf]
    have h₁ : vpower A≤_ := rotated_power k Z (horizontal_bound hr d)
    have h₂ : vpower B≤_ := rotated_power k Z (vertical_bound hr d)
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (vol_pos hr).le
    linarith
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [rotated]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  change (‖wave R k A x‖+‖wave R (mate ∘ k) B x‖)^2≤
    2*(‖wave R k A x‖^2+‖wave R (mate ∘ k) B x‖^2)
  nlinarith [sq_nonneg (‖wave R k A x‖-‖wave R (mate ∘ k) B x‖)]

end UV.SlabPhoton.Harmonics

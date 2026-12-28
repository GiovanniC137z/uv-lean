import UV.OpticalEndpointHopGround

/-! Frequency windows for a pathwise maximal Fourier estimate. The temporal sampling scale 32⁻ⁿ is coarser than the difference scale 512⁻ⁿ. Both resulting squared errors have a summable ratio of one half. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
namespace Window
open Gap

def separation := 1-Real.cos (1/512)

theorem sep_pos : 0<separation := by
  have h:=cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=1/512) le_rfl (by linarith [pi_gt_three])
    (by norm_num)
  simpa [separation] using sub_pos.mpr h

theorem turn {ν h:ℝ} (u:|ν*h|∈Icc (1/512:ℝ) 1) :
    separation≤‖1-UV.openingFourierWave ν h‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  refine le_trans ?_ (le_abs_self _)
  simp only [UV.openingFourierWave,Complex.sub_re,Complex.one_re,Complex.exp_re,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,sub_zero,exp_zero,one_mul]
  rw [separation,←cos_abs (ν*h)]
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (u.2.trans (by linarith [pi_gt_three])) u.1) _

def delta (T:ℝ) (n:ℕ) := T/512^n
def mesh (T:ℝ) (n:ℕ) := T/32^n

theorem grid_size (T:ℝ) (n:ℕ) : step T n=T/2^n := by
  rw [step,←pow_mul,mul_comm n 3,pow_mul,shrink_cube,div_pow,one_pow]
  ring

theorem small_step (T:ℝ) (n:ℕ) : delta T n=step T (9*n) := by
  rw [grid_size,pow_mul]
  norm_num [delta]

theorem large_step (T:ℝ) (n:ℕ) : mesh T n=step T (5*n) := by
  rw [grid_size,pow_mul]
  norm_num [mesh]

theorem reduction (n:ℕ) : (shrink^(9*n))^2 = ((1:ℝ)/64)^n := by
  rw [pow_mul,show 9=3*3 from rfl,pow_mul,shrink_cube,←pow_mul,mul_comm n 2,pow_mul]
  norm_num

theorem narrow {T:ℝ} (ht:0<T) (n:ℕ) :
    0<delta T n ∧ delta T n≤mesh T n :=
  ⟨by unfold delta;positivity,div_le_div_of_nonneg_left ht.le (by positivity : (0:ℝ)<32^n)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) (by norm_num) n)⟩

theorem shell {T:ℝ} (ht:0<T) (ν:ℝ) :
    |ν|≤T⁻¹ ∨ ∃ n:ℕ, |ν*delta T n|∈Icc (1/512:ℝ) 1 := by
  by_cases e:|ν|≤T⁻¹
  · exact Or.inl e
  have b:1≤|ν| * T := by rw [←div_le_iff₀ ht,one_div];exact le_of_not_ge e
  obtain ⟨n,a,c⟩:=exists_nat_pow_near b (by norm_num : (1:ℝ)<512)
  refine Or.inr ⟨n+1,?_⟩
  rw [abs_mul,abs_of_pos (narrow ht _).1,delta,←mul_div_assoc]
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,(div_le_one (by positivity)).mpr c.le⟩
  rw [pow_succ]
  linarith

end Window

end Hopping

end UV.OpticalMoment

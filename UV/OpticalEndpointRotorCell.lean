import UV.OpticalEndpointRotorWick

/-! Haar initial data on one fundamental cube. The holonomy is held fixed as the electric coupling varies, so its static momentum shift survives at order zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

abbrev Cell := Fin 3→ℝ
abbrev cube : Measure Cell := Measure.pi fun _=>volume.restrict (Ioc (0:ℝ) 1)
instance cube_probability : IsProbabilityMeasure cube := by
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  unfold cube
  infer_instance

def angleAt (x : Cell) : Spatial := (2*π) • WithLp.toLp 2 x
def bias (L : ℝ) (x : Cell) := L⁻¹ • angleAt x
theorem bias_m (L : ℝ) : Measurable (bias L) := by
  exact (show Continuous (bias L) by unfold bias angleAt; fun_prop).measurable

theorem projection (w : Fin 3→ℤ) :
    (∫ x,omegaPhase (inner ℝ (angleAt x) (omegaTorusInteger w)) ∂cube)=
      if w=0 then 1 else 0 := by
  refine Eq.trans ?_ (omega_uniform_twist_projection w)
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  have e : inner ℝ (WithLp.toLp 2 x : Spatial) (omegaTorusInteger w)=∑ i,(w i:ℝ)*x i := by
    simp [omegaTorusInteger,PiLp.inner_apply,RCLike.inner_apply]
  change omegaPhase (inner ℝ (angleAt x) (omegaTorusInteger w))=∏ j,omegaPhase (2*π*(w j:ℝ)*x j)
  rw [angleAt,real_inner_smul_left,e]
  simp only [Finset.mul_sum,omegaPhase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [mul_assoc]

def lifted (T L V₀ e : ℝ) (x : Cell) (z : Noise) (t : ℝ) : Spatial :=
  angleAt x+(e*L/sqrt V₀) • WithLp.toLp 2 (fun i=>motion T z i t)
theorem lift_start (T L V₀ e : ℝ) (x : Cell) (z : Noise) :
    lifted T L V₀ e x z 0=angleAt x := by simp [lifted,starts_at_zero]; right; rfl
theorem lift_static (T L V₀ t : ℝ) (x : Cell) (z : Noise) :
    L⁻¹ • lifted T L V₀ 0 x z t=bias L x := by simp [lifted,bias]
theorem lift_c (T L V₀ e : ℝ) (x : Cell) (z : Noise) :
    Continuous (lifted T L V₀ e x z) := by
  unfold lifted
  have c := continuous_pi fun i : Fin 3=>motion_c T z i
  exact continuous_const.add (continuous_const.smul (PiLp.continuous_toLp _ _ |>.comp c))

end Rotor

end UV.OpticalMoment

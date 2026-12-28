import UV.ZeroCollarModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The radial quadratic form and its local weak equation, including intervals touching the singular tip. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x y E : ℝ} {f : RealRadialL2} {a b : ℝ}
  {v h : ℝ → ℝ} (U : Solution x E f)

def cross (x : ℝ) (u g v h : ℝ → ℝ) (r : ℝ) :=
  g r*h r+wall x r*(u r*v r)

def quad (x : ℝ) (u g : ℝ → ℝ) (r : ℝ) := g r^2+wall x r*u r^2

theorem diag_cross (x : ℝ) (v h : ℝ → ℝ) : cross x v h v h=quad x v h := by
  simp only [cross,quad,pow_two]

theorem radial_inner {u v : ℝ → ℝ} {f g : RealRadialL2}
    (hf : ∀ᵐ r ∂radialMeasure,f r=u r) (hg : ∀ᵐ r ∂radialMeasure,g r=v r) :
    (∫ r in (0:ℝ)..1,u r*v r)=⟪f,g⟫_ℝ := by
  rw [intervalIntegral.integral_of_le zero_le_one,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with r h₁ h₂
  rw [h₁,h₂,Real.inner_apply,mul_comm]

theorem Solution.wall_integrable :
    IntervalIntegrable (fun r => wall x r*U.u r) volume 0 1 := by
  obtain ⟨C,hC⟩ := U.bound
  have hi : IntervalIntegrable (fun r => (wall x r-E)*U.u r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change Integrable _ radialMeasure
    rw [radial_measure_eq_open]
    apply (integrable_const C).mono'
    · exact (((wall_cont x).sub continuousOn_const).mul U.cont.continuousOn).aestronglyMeasurable
        measurableSet_Ioo
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact hC r hr
  simpa only [Pi.add_def,sub_mul,sub_add_cancel] using
    hi.add ((U.cont.intervalIntegrable 0 1).const_mul E)

theorem Solution.cross_integrable (hv : Continuous v) (hh : Continuous h) :
    IntervalIntegrable (cross x U.u U.g v h) volume 0 1 := by
  have he := U.wall_integrable.mul_continuousOn hv.continuousOn
  simpa only [cross,Pi.add_def,Pi.mul_def,mul_assoc] using
    ((U.slope.mul hh).intervalIntegrable 0 1).add he

theorem Solution.quad_integrable :
    IntervalIntegrable (quad x U.u U.g) volume 0 1 :=
  diag_cross x U.u U.g ▸ U.cross_integrable U.cont U.slope

theorem Solution.weak (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hv : Continuous v) (hh : Continuous h)
    (hd : ∀ r∈Ioo a b,HasDerivAt v (h r) r) (hl : v a=0) (hr : v b=0) :
    (∫ r in a..b,cross x U.u U.g v h r)=E*(∫ r in a..b,U.u r*v r) := by
  let W := fun r => cross x U.u U.g v h r-E*(U.u r*v r)
  have hs : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hab,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hi := (U.cross_integrable hv hh).mono_set hs
  have hj := ((U.cont.mul hv).intervalIntegrable a b (μ:=volume)).const_mul E
  have hD (r : ℝ) (h₁ : r∈Ioo a b) : HasDerivAt (fun r => U.g r*v r) (W r) r := by
    convert (U.second r ⟨ha.trans_lt h₁.1,h₁.2.trans_le hb⟩).mul (hd r h₁) using 1
    unfold W cross
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (U.slope.mul hv).continuousOn hD (hi.sub hj)
  unfold W at he
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,hl,hr,
      mul_zero,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem Solution.own (hu : ‖f‖=1) :
    (∫ r in (0:ℝ)..1,quad x U.u U.g r)=E := by
  rw [←diag_cross,U.weak le_rfl zero_le_one le_rfl U.cont U.slope U.first U.left U.right,
    radial_inner U.rep U.rep,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

end UV.QuarticTrace
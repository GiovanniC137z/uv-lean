import UV.ZeroShellRegular
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Off the two-body threshold one can differentiate the actual displacement integral. No global Lipschitz hypothesis on the square-root onset is required. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def rate (b t : ℝ) := 5*t^4 * (exp (-b*t^((2:ℝ)/3)) * (-1*t^((2:ℝ)/3)))

theorem density_rate (b t : ℝ) : HasDerivAt (fun x => density x t) (rate b t) b :=
  (((hasDerivAt_id' b).neg.mul_const (t^((2:ℝ)/3))).exp).const_mul (5*t^4)

theorem rate_bound {b t : ℝ} (hb : 0<b) (ht : t∈Ioc (0:ℝ) 1) :
    ‖rate b t‖ ≤ 5 := by
  have h := ht.1
  have h₁ : t^4≤1 := pow_le_one₀ h.le ht.2
  have h₂ : t^((2:ℝ)/3) ≤ 1 := rpow_le_one h.le ht.2 (by norm_num)
  have h₃ : exp (-b*t^((2:ℝ)/3)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [rate,norm_mul,Real.norm_of_nonneg (by positivity : 0≤5*t^4),norm_mul,norm_mul,norm_neg,norm_one,one_mul,
    Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0≤t^((2:ℝ)/3))]
  exact (mul_le_of_le_one_right (by positivity) (mul_le_one₀ h₃ (by positivity) h₂)).trans
    (by linarith)

theorem profile_diff {b : ℝ} (hb : 0<b) :
    DifferentiableAt ℝ (fun x => ∫ t in Ioc (0:ℝ) 1,density x t) b := by
  have hd (x : ℝ) : Continuous (density x) := by unfold density;fun_prop (disch:=norm_num)
  have hi : IntegrableOn (density b) (Icc 0 1) := (hd b).continuousOn.integrableOn_Icc (a:=0) (b:=1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioc 0 1)) (F:=density) (F':=rate) (x₀:=b) (bound:=fun _ => 5) hb
    (Eventually.of_forall fun x => (hd x).aestronglyMeasurable)
    (hi.mono_set Ioc_subset_Icc_self) ?_ ?_ (integrableOn_const (by simp))
    (ae_of_all _ fun t x _ => density_rate x t)).2.differentiableAt
  · exact (show Continuous (rate b) by unfold rate;fun_prop (disch:=norm_num)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    exact rate_bound (by linarith) ht

theorem density_diff {m s L : ℝ} (hL : 0<L) (hs : 4*m^2<s) (w : ℝ) :
    DifferentiableAt ℝ (massDensity L m w) s := by
  have h : 0<s/4-m^2 := by linarith
  have hr : DifferentiableAt ℝ (radius m) s :=
    (((differentiableAt_fun_id (𝕜:=ℝ) (x:=s)).div_const 4).sub_const (m^2)).sqrt h.ne'
  have hp : 0 < radius m s := sqrt_pos.mpr h
  have hf := (profile_diff (show 0 < (L*radius m s)^2 by positivity)).comp s
    ((hr.const_mul L).pow 2)
  exact ((hr.div_const 8).const_mul (w*surface)).mul ((hf.div_const _).pow 2)

end UV.MassShell
import UV.PowerRadialGround
import UV.HeatLinkGroundComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular Dirichlet ground states for the metric dr²+r^(2d)dθ².
The flux and Liouville equations are related by u=r^(d/2)ψ. -/
noncomputable section
open MeasureTheory Real Set Filter UV.WeightedRadial
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology
namespace UV.HeatLinkGround

def powerProfile (d : ℝ) (r : ℝ) := r^d

theorem profile_regular {d : ℝ} (hd : 1<d) :
    Continuous (powerProfile d) ∧ ContDiffOn ℝ 1 (powerProfile d) (Ioo 0 1) ∧
    (∀ r : ℝ, 0<r → 0<powerProfile d r) ∧ (∀ r∈Ioc (0:ℝ) 1, powerProfile d r≤1) := by
  refine ⟨continuous_rpow_const (by linarith),fun r hr => (contDiffAt_rpow_const_of_ne hr.1.ne').contDiffWithinAt,
    fun r hr => rpow_pos_of_pos hr _,fun r hr => rpow_le_one hr.1.le hr.2 (by linarith)⟩

theorem power_clock {d r : ℝ} (hd : 1<d) (hr : 0<r) (hr1 : r≤1) :
    profileClock (powerProfile d) r = (r⁻¹^(d-1)-1)/(d-1) := by
  rw [profileClock,if_pos hr]
  have ei : (∫ x in r..(1:ℝ),(powerProfile d x)⁻¹) = ∫ x in r..(1:ℝ),x^(-d) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr1] at hx
    exact (rpow_neg (hr.le.trans hx.1) d).symm
  rw [ei,integral_rpow (.inr ⟨by linarith,by rw [uIcc_of_le hr1]; exact fun h => hr.not_ge h.1⟩)]
  rw [one_rpow,inv_rpow hr.le,←rpow_neg hr.le,show -d+1 = -(d-1) by ring]
  field_simp [sub_ne_zero.mpr hd.ne',show (1:ℝ)-d≠0 by linarith]
  ring

theorem power_clock_tip {d : ℝ} (hd : 1<d) : Tendsto (profileClock (powerProfile d)) (𝓝[>] (0:ℝ)) atTop := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tendsto_inv_nhdsGT_zero
  have h : Tendsto (fun r : ℝ => (r⁻¹^(d-1)-1)/(d-1)) (𝓝[>] 0) atTop :=
    (tendsto_div_const_atTop_of_pos (sub_pos.mpr hd)).2 <| by
      apply tendsto_atTop.2
      intro b
      filter_upwards [ht.eventually_ge_atTop (b+1)] with r hr
      dsimp at hr ⊢
      linarith
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr h1
  exact (power_clock hd hr (le_of_lt (show r<1 from h1))).symm

def unitaryMode (d : ℝ) (ψ : ℝ→ℝ) (r : ℝ) := r^(d/2)*ψ r

def unitarySlope (d : ℝ) (ψ η : ℝ→ℝ) (r : ℝ) :=
  (d/(2*r)) * unitaryMode d ψ r + (r^(d/2))⁻¹ * η r

private theorem weight_grad (a : ℝ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun x : ℝ => x^a) (a/r*r^a) r := by
  convert Real.hasDerivAt_rpow_const (Or.inl hr.ne') using 1
  rw [rpow_sub_one hr.ne']
  ring

private theorem weight_sq {d r : ℝ} (hr : 0<r) : r^d = (r^(d/2))^2 := by
  rw [←rpow_mul_natCast hr.le]
  norm_num

theorem unitary_equation (d q E : ℝ) (ψ η : ℝ → ℝ)
    (hψ : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt ψ ((powerProfile d r)⁻¹*η r) r)
    (hη : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt η ((q^2*(powerProfile d r)⁻¹-E*powerProfile d r)*ψ r) r)
    (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    HasDerivAt (unitaryMode d ψ) (unitarySlope d ψ η r) r ∧
    HasDerivAt (unitarySlope d ψ η) ((potential d q r-E)*unitaryMode d ψ r) r := by
  have ha := weight_grad (d/2) hr.1
  have ha0 := (rpow_pos_of_pos hr.1 (d/2)).ne'
  have hu : HasDerivAt (unitaryMode d ψ) (unitarySlope d ψ η r) r := by
    convert ha.mul (hψ r hr) using 1
    unfold unitarySlope unitaryMode powerProfile
    rw [weight_sq (d:=d) hr.1]
    generalize hval : r^(d/2)=a at ha0 ⊢
    field_simp [hr.1.ne',ha0]
  refine ⟨hu,?_⟩
  have coef := (hasDerivAt_const r d).div ((hasDerivAt_id r).const_mul 2) (by change 2*r≠0; exact mul_ne_zero (by norm_num) hr.1.ne')
  convert (coef.mul hu).add ((ha.inv ha0).mul (hη r hr)) using 1
  dsimp only [id_eq,Pi.div_apply,Pi.mul_apply,Pi.add_apply,Pi.inv_apply]
  unfold potential unitarySlope unitaryMode powerProfile
  rw [weight_sq (d:=d) hr.1]
  generalize hval : r^(d/2)=a at ha0 ⊢
  field_simp [hr.1.ne',ha0]
  ring

end UV.HeatLinkGround

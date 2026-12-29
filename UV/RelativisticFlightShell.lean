import UV.RelativisticFlightVisits

/-! Squared displacement per small-lapse bin decreases at a summable geometric rate. The large-lapse bin uses the positive mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {m:ℝ}
def second:ℝ:=∫ z,‖z‖^2 ∂heat
theorem second_nn:0≤second:=integral_nonneg fun _=>sq_nonneg _

theorem shift_m:Measurable shift:=by unfold shift;fun_prop
theorem shift_squared (a:Leap):‖shift a‖^2=(1/a.1^2)*‖a.2‖^2:=by
  rw [shift,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,one_div]

theorem inverse_square (hm:0<m):Integrable (fun v=>1/v^2) (speeds m):=by
  rw [speeds,integrable_withDensity_iff_integrable_smul₀'
    (speed_m m).ennreal_ofReal.aemeasurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (speed_pos m _).le,smul_eq_mul,speed,
    show ∀ a b:ℝ,a/√π*(1/b)=a/b/√π from fun _ _=>by ring]
  exact (weighted_int hm).div_const _

theorem shift_int (hm:0<m):Integrable (fun a=>‖shift a‖^2) (leaps m):=by
  simp_rw [shift_squared]
  exact (inverse_square hm).mul_prod (heat_moments 2)

theorem rate_ae (m:ℝ) (s:ℕ):∀ᵐ v ∂rate m s,v∈bin s:=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem bin_inverse (hm:0<m) (n:ℕ):
    (∫ v,1/v^2 ∂rate m (n+1))≤(4/√π)/(4:ℝ)^n:=by
  have a:Integrable (fun v=>1/v^2) (rate m (n+1)):=by
    apply (inverse_square hm).mono_measure
    rw [←rate_sum]
    exact Measure.le_sum _ _
  have b:0<(4:ℝ)^n:=by positivity
  have c:(rate m (n+1)).real univ≤(4/√π)*4^n:=by
    have r:(rate m (n+1)).real univ=(∫ v in bin (n+1),speed m v):=by
      rw [←show (∫ _,(1:ℝ) ∂rate m (n+1))=(rate m (n+1)).real univ from by
        rw [integral_const,smul_eq_mul,mul_one],rate,
        integral_withDensity_eq_integral_toReal_smul (speed_m _).ennreal_ofReal
          (.of_forall fun _=>ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (speed_pos _ _).le,smul_eq_mul,mul_one]
    rw [r]
    refine le_trans (integral_mono_of_nonneg (.of_forall fun v=>(speed_pos m v).le)
      (integrable_const _) (.of_forall fun v=>speed_bound m v)) ?_
    rw [integral_const,smul_eq_mul]
    simp only [Measure.real,Measure.restrict_apply_univ,bin,edge,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by rw [pow_succ];linarith : 0≤(4:ℝ)^(n+1)-4^n)]
    rw [pow_succ];field_simp;linarith
  refine le_trans (integral_mono_ae a (integrable_const (1/((4:ℝ)^n)^2)) ?_) ?_
  · filter_upwards [rate_ae m (n+1)] with v hv
    have p:(4:ℝ)^n<v:=hv.1
    gcongr
  rw [integral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0≤1/((4:ℝ)^n)^2)).trans_eq
    (by field_simp)


end UV.Flight

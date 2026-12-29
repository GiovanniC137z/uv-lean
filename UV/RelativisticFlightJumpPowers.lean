import UV.RelativisticFlightJump

/-! All positive even displacement moments for the massive jump measure. Large displacements use the mass exponential, so no small-jump integrability is lost. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {m v:ℝ}
theorem survival_pay (x:ℝ) (n:ℕ):exp (-x^2)*(x^2)^n≤n.factorial:=by
  rw [exp_neg,←div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (sq_nonneg _) n)

theorem lapse_income (hm:0<m) (n:ℕ) (a:0<v):
    speed m v*(1/v^2)^(n+1)≤
      (((n.factorial:ℝ)/(m/2)^(2*n))/√π)*(survival (m/2) v/v^2):=by
  have b:=exp_le_exp.mpr (show -((m/v)^2)≤-((m/2/v)^2)+ -((m/2/v)^2) by
    field_simp;linarith [sq_nonneg m])
  rw [Real.exp_add] at b
  rw [speed,survival]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b (sqrt_nonneg _))
    (by positivity)).trans ?_
  have g:=survival_pay (m/2/v) n
  calc
    _=exp (-((m/2/v)^2))*((m/2/v)^2)^n*
      (((m/2)^(2*n))⁻¹/√π*(survival (m/2) v/v^2)):=by
        rw [survival,pow_succ (1/v^2) n,pow_mul]
        simp only [div_pow,one_pow]
        field_simp
    _≤_:= (mul_le_mul_of_nonneg_right g (show 0≤((m/2)^(2*n))⁻¹/√π*
        (survival (m/2) v/v^2) from by have r:=survival_pos (m/2) v;positivity)).trans_eq (by ring)

theorem speed_powers (hm:0<m) {n:ℕ} (hn:0<n):
    Integrable (fun v=>(1/v^2)^n) (speeds m):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [speeds,integrable_withDensity_iff_integrable_smul₀'
    (speed_m m).ennreal_ofReal.aemeasurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (speed_pos m _).le,smul_eq_mul]
  apply ((weighted_int (half_pos hm)).const_mul
    (((n.factorial:ℝ)/(m/2)^(2*n))/√π)).mono' (by have h:=speed_m m;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (speed_pos _ _).le (by positivity))]
  exact lapse_income hm n hv

theorem jump_powers (hm:0<m) {n:ℕ} (hn:0<n):
    Integrable (fun a=>‖shift a‖^(2*n)) (leaps m):=by
  simp_rw [pow_mul,shift_squared,mul_pow]
  have h:=heat_moments (2*n)
  simp_rw [pow_mul] at h
  exact (speed_powers hm hn).mul_prod h


end UV.Flight

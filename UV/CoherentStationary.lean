import UV.CoherentSolution

/-! The normalized wavefunction and Gaussian law of one innovation, with their actual Lebesgue and probability integrals. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open scoped ComplexConjugate

def density (w : ℝ) (x : Space n) := (mass w n)⁻¹ * heat w x
def stationary (w : ℝ) (n : ℕ) := volume.withDensity fun x : Space n => ENNReal.ofReal (density w x)

theorem heat_mass (hw : 0<w) (n : ℕ) : ∫ x : Space n, heat w x=mass w n := by
  have he := spatial hw (0:Space n)
  simp only [phase,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero,
    integral_complex_ofReal] at he
  exact_mod_cast he

theorem density_int (hw : 0<w) (n : ℕ) : Integrable (density (n:=n) w) :=
  (heat_integrable hw).const_mul _
theorem density_pos (hw : 0<w) (x : Space n) : 0<density w x :=
  mul_pos (inv_pos.mpr (mass_pos hw n)) (exp_pos _)

theorem stationary_probability (hw : 0<w) (n : ℕ) : IsProbabilityMeasure (stationary w n) := by
  constructor
  rw [stationary,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (density_int hw n)
      (.of_forall fun x => (density_pos hw x).le)]
  unfold density
  rw [integral_const_mul,heat_mass hw,inv_mul_cancel₀ (mass_pos hw n).ne', ENNReal.ofReal_one]

theorem characteristic (hw : 0<w) (k : Space n) :
    (∫ x,phase k x ∂stationary w n) = (exp (-(‖k‖^2)/(4*w)):ℂ) := by
  rw [stationary,integral_withDensity_eq_integral_toReal_smul
    (by unfold density heat;fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (x : Space n) : phase k x=phase x k := by
    rw [phase,phase,real_inner_comm]
  simp_rw [ENNReal.toReal_ofReal (density_pos hw _).le,Complex.real_smul,density,
    Complex.ofReal_mul,mul_assoc,he]
  rw [integral_const_mul,spatial hw,←Complex.ofReal_mul]
  have hn := (mass_pos hw n).ne'
  unfold mass at *
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem state_eq (w : ℝ) (k x : Space n) :
    state w k x=(normC w n:ℂ)*(exp (-w*‖x‖^2/2):ℂ)*phase k x := by
  rw [state,phase,Complex.ofReal_exp,Complex.exp_add,mul_assoc]

theorem ground_phase (w : ℝ) (k x : Space n) :
    state w k x=state w 0 x*phase k x := by
  rw [state_eq,state_eq w 0]
  simp [phase]

theorem ground_pos (hw : 0<w) (x : Space n) : state w 0 x ≠ 0 := by
  rw [state]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (normC_pos hw n).ne') (Complex.exp_ne_zero _)

theorem ground_sq (hw : 0<w) (x : Space n) :
    conj (state w 0 x)*state w 0 x=(density w x:ℂ) := by
  have hz : phase 0 x=1 := by simp [phase]
  rw [state_eq,hz,mul_one,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,←Complex.ofReal_mul,
    ←Complex.ofReal_mul,mul_mul_mul_comm,←sq,←exp_add,normC,inv_pow,Real.sq_sqrt (mass_pos hw _).le]
  unfold density heat
  ring_nf

theorem base_pair (hw : 0<w) (k : Space n) :
    (∫ x,conj (state w 0 x)*state w k x) = (exp (-(‖k‖^2)/(4*w)):ℂ) := by
  rw [←characteristic hw k,stationary,integral_withDensity_eq_integral_toReal_smul
    (by unfold density heat;fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ground_phase w k,←mul_assoc,ground_sq hw,Complex.real_smul,
    ENNReal.toReal_ofReal (density_pos hw _).le]

end UV.CoherentVisit

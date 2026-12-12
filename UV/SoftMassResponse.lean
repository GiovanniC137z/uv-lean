import UV.KernelPowerIntegral
import UV.CliffordLateTraceIdentities
import UV.EarlyDisplayedFormulaClosures

/-! Soft transverse response of the first-order induced determinant.
The zero-transfer result is a limit of the full continuum correlation
on one fixed Euclidean plane. The regulator depth remains positive
through this limit. -/
noncomputable section
namespace UV.SoftMass
open Real MeasureTheory Filter Set Matrix
open scoped RealInnerProductSpace Topology

def vertexTrace (m : ℝ) (i : Fin 4) (k l : DiracMomentum) :=
  Matrix.trace (freeDiracPropagator m k * euclideanGamma i *
    freeDiracPropagator m l * euclideanGamma i)

theorem trace_sign (m : ℝ) (i : Fin 4) (k l : DiracMomentum) :
    Matrix.trace (bareWardLine m k i * bareWardLine m l i) =
      -vertexTrace m i k l := by
  unfold bareWardLine vertexTrace
  rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,←mul_assoc,
    Complex.I_mul_I,neg_one_mul]
  congr 1
  rw [Matrix.trace_mul_cycle (freeDiracPropagator m k * euclideanGamma i)
    (freeDiracPropagator m l) (euclideanGamma i)]
  simp only [mul_assoc]

theorem spin_zero (m : ℝ) (i : Fin 4) (k : DiracMomentum) :
    vertexTrace m i k k =
      ((4*(m^2+‖k‖^2-2*(k i)^2)/(m^2+‖k‖^2)^2 : ℝ):ℂ) := by
  rw [←neg_neg (vertexTrace _ _ _ _),←trace_sign,bareWardLine_diagonal_mixed_trace,
    real_inner_self_eq_norm_sq,←Complex.ofReal_neg,Complex.ofReal_inj]
  rw [add_comm (m^2),sq (‖k‖^2 + m^2)]
  ring

/-- Spin trace integral with the two end factors at each insertion and
the sign from the charged negative log determinant. -/
def density (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) : ℂ :=
  ((-e^2 / (2*π)^4 * exp (-2*L*(‖k‖+‖k+Q‖)) : ℝ):ℂ) * vertexTrace m i k (k+Q)

def transverse (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) : ℂ :=
  ∫ k,density L m e i Q k

def radial (L m r : ℝ) := r^3 * exp (-4*L*r) * (m^2+r^2/2)/(m^2+r^2)^2

def coefficient (L m e : ℝ) := -e^2/(2*π^2) * ∫ r in Ioi (0:ℝ), radial L m r

theorem profile (L : ℝ) (k : DiracMomentum) :
    kernel (2*L) 0 (‖k‖^2) = exp (-2*L*‖k‖) := by
  simp [kernel,depthProfile,Real.sqrt_sq (norm_nonneg _)]

theorem density_ward (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :
    density L m e i Q k =
      -bareWardPolarizationIntegrand (kernel (2*L) 0) m e Q i i k := by
  unfold density bareWardPolarizationIntegrand bareWardTensor
  rw [trace_sign,profile,profile,←exp_add,←mul_add,_root_.zpow_neg,show (2*π)^(4:ℤ) = (2*π)^(4:ℕ) from rfl]
  push_cast
  ring

theorem density_integrable {L : ℝ} (hL : 0<L) (m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Integrable (density L m e i Q) := by
  simp_rw [show density L m e i Q = fun k => -bareWardPolarizationIntegrand
      (kernel (2*L) 0) m e Q i i k from funext (density_ward L m e i Q)]
  exact (bareWardPolarizationIntegrand_integrable_of_square
    (by unfold kernel depthProfile; fun_prop)
    (oqed_kernel_square_integrable (by positivity) le_rfl) _ _ _ _ _).neg

private theorem radial_change (L m : ℝ) {r : ℝ} (hr : 0<r) :
    2*r*((r^2*(r^2+2*m^2)/(r^2+m^2)^2)*kernel (2*L) 0 (r^2)^2) =
      4*radial L m r := by
  simp only [kernel,depthProfile,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_zero,
    Real.sqrt_sq hr.le, sq (exp _),←exp_add,radial]
  rw [add_comm (m^2)]
  ring

theorem radial_integrable {L : ℝ} (hL : 0<L) (m : ℝ) :
    IntegrableOn (radial L m) (Ioi 0) := by
  have hi := qedKappa_density_integrable (F:=kernel (2*L) 0)
    (by unfold kernel depthProfile; fun_prop) (oqed_kernel_square_integrable (by positivity) le_rfl) m
  have h := (integrableOn_square_substitution _).mp hi
  apply (h.const_mul (1/4:ℝ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [radial_change L m hr]
  ring

theorem coefficient_ward (L m e : ℝ) :
    coefficient L m e = -qedKappa (kernel (2*L) 0) m e := by
  unfold coefficient qedKappa
  conv_rhs => rw [←integral_square_substitution]
  have eq : (∫ r in Ioi (0:ℝ), 2*r*
      (r^2*(r^2+2*m^2)/(r^2+m^2)^2*kernel (2*L) 0 (r^2)^2)) =
      ∫ r in Ioi (0:ℝ), 4*radial L m r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ hr => radial_change _ _ hr
  rw [eq,integral_const_mul]
  ring

theorem soft_limit {L : ℝ} (hL : 0<L) (m e : ℝ) (i : Fin 4) :
    Tendsto (transverse L m e i) (𝓝 0) (𝓝 (coefficient L m e:ℂ)) := by
  have hf : Measurable (kernel (2*L) 0) := by unfold kernel depthProfile; fun_prop
  have hs := oqed_kernel_square_integrable (a:=2*L) (M:=0) (by positivity) le_rfl
  have h := ((bareWardPolarization_continuous_of_square hf hs m e i i).tendsto 0).neg
  have eq : transverse L m e i = fun Q => -bareWardPolarization (kernel (2*L) 0) m e Q i i := by
    funext Q
    simp only [transverse,density_ward,integral_neg,bareWardPolarization_eq_integral]
  rw [eq,coefficient_ward,Complex.ofReal_neg]
  simpa only [bareWardPolarization_zero hf hs,if_true,mul_one] using h

theorem coefficient_negative {L e : ℝ} (hL : 0<L) (m : ℝ) (he : e≠0) :
    coefficient L m e < 0 := by
  rw [coefficient_ward]
  exact neg_lt_zero.mpr (oqed_qedKappa_pos (by positivity) le_rfl he _)

end UV.SoftMass

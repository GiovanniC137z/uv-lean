import UV.HeatLinkEachLeg

/-! Continuum heat-link determinant coefficients with the common momentum
delta removed. The positive order log is represented by the normalized
mass primitive of the relative inverse, as in eq:s6-massres. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks
open Soft
local instance instMeasurableSpaceHeatLinkSoftDeterminant : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkSoftDeterminant : BorelSpace DiracMatrix := ⟨rfl⟩
local instance instSecondCountableTopologyHeatLinkSoftDeterminant : SecondCountableTopology (UnitVector K) :=
  inferInstanceAs (SecondCountableTopology (↥{u : K | ‖u‖=1}))
variable {r : ℕ} {a m : ℝ}

/-- The positive-order mixed determinant coefficient defined with the
zero-at-infinite-mass prescription. For nonempty label sets the free
subtraction has identically zero coefficient. The trace is linear and
is taken after integration of the full matrix. -/
def heatLogVertex (a m e : ℝ) (u : Fin r → UnitVector K) (p : Q r) : ℂ :=
  ((e^r * ((2*π)^4)⁻¹ * ∏ j,exp (-(a*‖p j‖)) : ℝ):ℂ) *
    (∫ v in Ioi m, ∫ k,jetDensity m a u p v k).trace

theorem heatLogVertex_measurable (ha : 0<a) (hm : 0<m) (e : ℝ) :
    Measurable (fun z : (Fin r → UnitVector K) × Q r => heatLogVertex a m e z.1 z.2) := by
  have hi := massJet_measurable hm ha (Finset.univ : Finset (Fin r))
  have hj : Measurable (fun z : ((Fin r → UnitVector K) × Q r) × ℝ =>
      ∫ k,jetDensity m a z.1.1 z.1.2 z.2 k) := by
    have hh := hi.comp (measurable_fst.comp measurable_fst |>.prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hh.stronglyMeasurable.integral_prod_right').measurable
  apply Measurable.mul (by fun_prop)
  exact (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
    (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi m))).measurable

/-- The estimate in eq:s6-eachleg holds uniformly over unit polarizations
on the locked plane, even off momentum conservation. -/
theorem heatLogVertex_each_leg (hr : 0<r) (ha : 0<a) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ (e : ℝ) (u : Fin r → UnitVector K) (p : Q r),
      ‖heatLogVertex a m e u p‖ ≤ C*|e|^r * ∏ j,softLeg a (p j) := by
  obtain ⟨B,hB,H⟩ := integrated_massJet_soft hr hm ha
  refine ⟨((2*π)^4)⁻¹*4*B,by positivity,fun e u p => ?_⟩
  have h0 : 0≤∏ j,exp (-(a*‖p j‖)) := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  rw [heatLogVertex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg (show 0≤((2*π)^4)⁻¹ by positivity),abs_of_nonneg h0]
  have ht := (wilson_trace_le_opnorm _).trans (mul_le_mul_of_nonneg_left (H u p).2 (by norm_num))
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
  simp only [softLeg,Finset.prod_mul_distrib,w]
  ring

end UV.HeatLinkMarks

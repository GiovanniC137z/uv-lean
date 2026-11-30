import UV.WilsonWienerLengthLift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! Fourier differentiation on the length torus with its probability
Haar measure and the actual spin matrix operator norm. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory Finset AddCircle UnitAddTorus Complex
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private theorem char_space_add (k : Frequency) (x y : LengthTorus) :
    mFourier k (x+y)=mFourier k x*mFourier k y := by
  simp [mFourier,fourier_apply,AddCircle.toCircle_add,Finset.prod_mul_distrib]

private theorem char_axis (k : Frequency) (j : Fin 4) (t : ℝ) :
    mFourier k (chartPoint (t • axis j))=Complex.exp ((2*π*Complex.I*(k j:ℂ))*(t:ℂ)) := by
  rw [mFourier,ContinuousMap.coe_mk,Finset.prod_eq_single j]
  · simp [chartPoint,axis]
  · intro i _ hi
    simp [chartPoint,axis,Pi.single_eq_of_ne hi]
  · simp

variable {F : Symbol}
theorem SmoothLength.coeff_derivative (H : SmoothLength F) (j : Fin 4) (k : Frequency) :
    mFourierCoeff (coordDerivative H j) k=(2*π*Complex.I*(k j:ℂ)) • mFourierCoeff F k := by
  let shift := fun t : ℝ => chartPoint (t • axis j)
  let f := fun (t : ℝ) (x : LengthTorus) => mFourier (-k) x • F (x+shift t)
  let d := fun (t : ℝ) (x : LengthTorus) => mFourier (-k) x • coordDerivative H j (x+shift t)
  let c := 2*π*Complex.I*(k j:ℂ)
  have hz : shift 0=0 := by ext i; simp [shift,chartPoint]
  have meas {G : Symbol} (hG : SmoothLength G) (t : ℝ) : StronglyMeasurable (fun x : LengthTorus => mFourier (-k) x • G (x+shift t)) :=
    (mFourier (-k)).continuous.stronglyMeasurable.smul
      (hG.stronglyMeasurable.comp_measurable (measurable_id.add_const _))
  obtain ⟨B,bd⟩ := H.bounded
  obtain ⟨C,cd⟩ := (H.coord j).bounded
  have i0 : Integrable (f 0) := Integrable.of_bound (meas H 0).aestronglyMeasurable B
    (.of_forall fun x => by simpa only [f,norm_smul,norm_character,one_mul] using bd (x+shift 0))
  have deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
    (F:=f) (F':=d) (x₀:=0) (bound:=fun _ => C)
    (.of_forall fun t => (meas H t).aestronglyMeasurable) i0 (meas (H.coord j) 0).aestronglyMeasurable
    (.of_forall fun x t _ => by simpa only [d,norm_smul,norm_character,one_mul] using cd (x+shift t))
    (integrable_const C) (.of_forall fun x t _ => (H.line_derivative j x t).const_smul (mFourier (-k) x))).2
  have changeI (t : ℝ) : (∫ x,f t x)=Complex.exp (c*(t:ℂ)) • mFourierCoeff F k := by
    rw [←char_axis, mFourierCoeff,←integral_smul]
    rw [←integral_add_right_eq_self (fun x : LengthTorus => mFourier k (shift t) • (mFourier (-k) x • F x)) (shift t)]
    apply integral_congr_ae
    filter_upwards with x
    have un : mFourier k (shift t)*mFourier (-k) (shift t)=1 := by
      rw [←mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
    simp only [f,char_space_add,smul_smul]
    congr 1
    linear_combination -(mFourier (-k) x)*un
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (c*(t:ℂ)) • mFourierCoeff F k)
      (c • mFourierCoeff F k) 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul c).cexp.smul_const (mFourierCoeff F k)
  rw [funext changeI] at deriv
  simpa only [d,hz,add_zero,mFourierCoeff] using deriv.unique hd

theorem SmoothLength.coeff_power_bound (H : SmoothLength F) (j : Fin 4) (n : ℕ) :
    ∃ C : ℝ,∀ k : Frequency, |2*π*(k j:ℝ)|^n*‖mFourierCoeff F k‖≤C := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,bd⟩ := H.bounded
    refine ⟨C,fun k => ?_⟩
    simp only [pow_zero,one_mul,mFourierCoeff]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_smul,norm_character,one_mul]
    have major := integral_mono_of_nonneg (f:=fun x : LengthTorus => ‖F x‖) (.of_forall fun _ => norm_nonneg _)
      (integrable_const (μ:=volume) C) (.of_forall bd)
    simpa using major
  | succ n ih =>
    obtain ⟨C,bd⟩ := ih (H.coord j)
    refine ⟨C,fun k => ?_⟩
    have b := bd k
    rw [H.coeff_derivative,norm_smul] at b
    have normC : ‖2*π*Complex.I*(k j:ℂ)‖=|2*π*(k j:ℝ)| := by
      simp [abs_mul]
    rw [normC] at b
    simpa only [pow_succ,mul_assoc] using b

end UV.WilsonWiener

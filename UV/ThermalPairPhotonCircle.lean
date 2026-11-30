import UV.ThermalPairPhotonFourier
import UV.ThermalPairRoutedGraphTime
import Mathlib.Analysis.Fourier.AddCircle

/-! Uniform Fourier inversion for the actual magnetic standing-mode two-point
function and absolute exchange of all photon frequencies under a time integral. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real MeasureTheory AddCircle Set UV.SectorPlane Smeared

private def oscillatorKernel (β d r : ℝ) (j : MaxwellMode) (τ : ℝ) : ℂ :=
  let k := photonFrequency d j
  (((k/2)*exp (-(2*r)*k)*(exp (-τ*k)+exp (-(β-τ)*k))/(1-exp (-β*k)) : ℝ) : ℂ)

private theorem oscillator_endpoints (β d r : ℝ) (j : MaxwellMode) :
    oscillatorKernel β d r j 0 = oscillatorKernel β d r j β := by
  simp [oscillatorKernel,add_comm]

def magneticCircle {β : ℝ} [Fact (0<β)] (d r : ℝ) (j : MaxwellMode) : C(AddCircle β,ℂ) :=
  ⟨liftIoc β 0 (oscillatorKernel β d r j),liftIoc_zero_continuous (oscillator_endpoints β d r j)
    (show Continuous (oscillatorKernel β d r j) by unfold oscillatorKernel; fun_prop).continuousOn⟩

theorem magnetic_circle_trace {β d m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (r : ℝ) (j : MaxwellMode) {τ : ℝ} (ht : τ∈Icc 0 β) :
    magneticCircle d r j (τ:AddCircle β) = magneticTime hd β m r j j τ := by
  have e : magneticTime hd β m r j j τ = oscillatorKernel β d r j τ := by
    rw [magneticTime,dif_pos ⟨ht.1,ht.2⟩,magnetic_readout_time hb.out hd hm,if_pos rfl,one_mul]
    rfl
  rw [e]
  change liftIoc β 0 (oscillatorKernel β d r j) (τ:AddCircle β) = _
  rcases eq_or_lt_of_le ht.1 with h|pos
  · subst τ
    have ends : oscillatorKernel β d r j 0 = oscillatorKernel β d r j (0+β) := by simpa using oscillator_endpoints β d r j
    rw [liftIoc_eq_liftIco ends]
    exact liftIco_zero_coe_apply ⟨le_rfl,hb.out⟩
  · exact liftIoc_zero_coe_apply ⟨pos,ht.2⟩

def magneticCoefficient (β d r : ℝ) (j : MaxwellMode) (n : ℤ) : ℂ :=
  (β:ℂ)⁻¹ * (Graph.magneticLine (2*π/β) d r (n,j.2.val):ℂ)

theorem magnetic_circle_fourier {β d m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (r : ℝ) (j : MaxwellMode) (n : ℤ) :
    fourierCoeff (magneticCircle (β:=β) d r j) n = magneticCoefficient β d r j n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (0:ℝ),zero_add,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,one_div]
  unfold magneticCoefficient
  congr 1
  have e := magnetic_readout_fourier hb.out hd hm r j j (-n)
  simp only [if_true,one_mul] at e
  have even : Graph.magneticLine (2*π/β) d r (-n,j.2.val) = Graph.magneticLine (2*π/β) d r (n,j.2.val) := by
    simp [Graph.magneticLine]
  rw [←even,←e]
  apply intervalIntegral.integral_congr
  intro τ ht
  rw [uIcc_of_le hb.out.le] at ht
  dsimp only
  rw [magnetic_circle_trace hd hm r j ht,fourier_coe_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

theorem magnetic_coefficients_absolute {β d r : ℝ} (hβ : 0<β) (hd : 0<d) (hr : 0<r) (j : MaxwellMode) :
    Summable (fun n => ‖magneticCoefficient β d r j n‖) := by
  have ht : 0<2*π/β := div_pos (by positivity) hβ
  have inj : Function.Injective (fun n : ℤ => ((n,j.2.val):Graph.Transfer)) := fun _ _ e => congrArg Prod.fst e
  have S := (Graph.magnetic_summable ht hd hr).comp_injective inj
  simpa only [magneticCoefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Graph.magnetic_nonneg ..)]
    using S.mul_left ‖(β:ℂ)⁻¹‖

/-- Convergence in the uniform norm includes the coincident-time value
at the identified thermal endpoints. -/
theorem magnetic_circle_inversion {β d r : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hr : 0<r) (j : MaxwellMode) :
    HasSum (fun n => magneticCoefficient β d r j n • (fourier n : C(AddCircle β,ℂ))) (magneticCircle d r j) := by
  have coeff := magnetic_circle_fourier (β:=β) hd (m:=1) zero_lt_one r j
  have sm := (magnetic_coefficients_absolute hb.out hd hr j).of_norm
  rw [←funext coeff] at sm
  simp_rw [←coeff]
  exact hasSum_fourier_series_of_summable sm

/-- For any finite family of physical photon edges at measurable circle
differences, all independent frequency sums may pass through an integrable
charged time factor. The sum of the integrals of absolute values is finite. -/
theorem magnetic_product_integral {β d r : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hr : 0<r)
    {V X : Type*} [Fintype V] [MeasurableSpace X] {μ : Measure X} (j : V → MaxwellMode)
    (time : V → X → AddCircle β) (ht : ∀ v, Measurable (time v)) {g : X → ℂ} (hg : Integrable g μ) :
    let F (n : V → ℤ) (x : X) := (∏ v,magneticCoefficient β d r (j v) (n v) * fourier (n v) (time v x)) * g x
    Summable (fun n => ∫ x, ‖F n x‖ ∂μ) ∧
      (∫ x, (∏ v,magneticCircle d r (j v) (time v x)) * g x ∂μ) = ∑' n, ∫ x,F n x ∂μ := by
  classical
  intro F
  let c := fun (v : V) n => magneticCoefficient β d r (j v) n
  let B (n : V → ℤ) := ∏ v, ‖c v (n v)‖
  have Bsum : Summable B := wilson_summable_product (g:=fun v n => ‖c v n‖) (fun _ _ => norm_nonneg _) (fun v => magnetic_coefficients_absolute hb.out hd hr (j v))
  have norm (v : V) (n : ℤ) (x : X) : ‖c v n * fourier n (time v x)‖ = ‖c v n‖ := by
    rw [norm_mul,show ‖fourier n (time v x)‖=1 from Circle.norm_coe _,mul_one]
  have nn (n : V → ℤ) (x : X) :
      ‖∏ v, c v (n v) * fourier (n v) (time v x)‖ = B n := by simp only [norm_prod,norm,B]
  have row (n : V → ℤ) : Integrable (F n) μ := by
    apply hg.bdd_mul
    · exact (Finset.measurable_prod _ fun v _ =>
        measurable_const.mul ((fourier (n v)).continuous.measurable.comp (ht v))).aestronglyMeasurable
    · exact ⟨B n,fun x => (nn n x).le⟩
  have Fnorm (n : V → ℤ) (x : X) : ‖F n x‖ = B n * ‖g x‖ := by
    rw [show F n x = _ * g x from rfl,norm_mul,nn]
  have sm : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    simpa only [Fnorm,integral_const_mul] using Bsum.mul_right (∫ x, ‖g x‖ ∂μ)
  refine ⟨sm,?_⟩
  rw [integral_tsum_of_summable_integral_norm row sm]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [F]
  rw [tsum_mul_right]
  congr 1
  have one (v : V) : (∑' n, c v n * fourier n (time v x)) = magneticCircle d r (j v) (time v x) :=
    ((ContinuousMap.evalCLM ℂ (time v x)).hasSum (magnetic_circle_inversion hd hr (j v))).tsum_eq
  have abs (v : V) : Summable (fun n => ‖c v n * fourier n (time v x)‖) := by
    simp only [norm]
    exact magnetic_coefficients_absolute hb.out hd hr (j v)
  exact ((Graph.complex_assignment_sum (fun v n => c v n * fourier n (time v x)) abs).2.trans
    (Finset.prod_congr rfl (fun v _ => one v))).symm

end UV.ThermalPair.PhotonTrace

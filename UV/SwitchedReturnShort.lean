import UV.SwitchedReturnCovariance
import UV.SwitchedReturnHeat
import UV.SwitchedReturnMoments
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Contractible short dwell: joint integrability in the smaller depth, dwell
time, free radial Gaussian endpoint, and rescaled three-dimensional heat lift. -/
noncomputable section
namespace UV.ClosedReturn
open Set Filter Real MeasureTheory ProbabilityTheory UV.NeutralTipCharge UV.SectorPlane UV.NeutralTipMaxwell
open private midDepth from UV.ClosedReturnFourier
open private density_cap from UV.SwitchedReturnHeat

private theorem variance_measurable {S : Type*} [MeasurableSpace S] {d V : ℝ} (hd : 0<d) (hv : 0<V)
    {r : S → ℝ} (mr : Measurable r) (hr : ∀ s, 0<r s) {z : S → Spatial} (mz : Measurable z) :
    Measurable (fun s => variance (fun _ => d) V (r s) (z s)) := by
  have seg : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  let f := fun k s => transverseTerm (fun _ => d) (r s) (z s) k
  have mf (k) : Measurable (f k) := by
    by_cases hk : k=0
    · simp only [f,transverseTerm,weight,if_pos hk,zero_mul]; exact measurable_const
    · simp only [f,transverseTerm,weight,if_neg hk,transverse]; fun_prop
  have sm s := (torus_projection_identity (δ:=fun _ => d) hd (fun _ => le_rfl) (hr s) hv (z s)).2.1
  apply Measurable.div_const _ (2*V)
  exact measurable_of_tendsto_metrizable' atTop (fun I : Finset OrderedHopWinding =>
    Finset.measurable_sum I (fun k _ => mf k)) (tendsto_pi_nhds.mpr fun s => (sm s).hasSum)

private theorem standard_radial_moment (n : ℕ) :
    Integrable (fun v : ℝ => (2*v^2+1)^n) (gaussianReal 0 1) := by
  have im := integrable_pow_abs_of_integrable_exp_mul (μ:=gaussianReal 0 1) (X:=fun x : ℝ => x)
    (one_ne_zero' ℝ) (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) (2*n)
  apply (((integrable_const (1:ℝ)).add im).const_mul ((3:ℝ)^n)).mono' (by fun_prop)
  apply ae_of_all; intro v
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ 3^n*(1+|v|^(2*n))
  rw [pow_mul,sq_abs]
  rcases le_total (v^2) 1 with small|large
  · exact (pow_le_pow_left₀ (by positivity) (show 2*v^2+1≤3 by linarith) n).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (sq_nonneg v) n]))
  · have h := pow_le_pow_left₀ (by positivity) (show 2*v^2+1≤3*(v^2) by linarith) n
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def shortDwell := {x : ℝ×ℝ | x.1∈Ioo (0:ℝ) 1 ∧ x.2∈Ioo (0:ℝ) (x.1^5)}

/-- Fold the free radial increment toward the larger endpoint. The full
Gaussian comparison integrates both halves with the same size; a single
ordering can be restricted to the positive half. The early rescaled spatial
lift has law heatStepLaw κ, and the reverse lift retains its own heat density. -/
theorem switched_short_chord_moment {d κ : ℝ} (hd : 0<d) (hk : 0<κ) (n j : ℕ) :
    let clock := (volume.prod volume).restrict shortDwell
    let marks := (gaussianReal 0 1).prod (heatStepLaw κ)
    Integrable (fun x : (ℝ×ℝ)×ℝ×Spatial =>
      let b := x.1.1; let τ := x.1.2; let v := x.2.1; let y := x.2.2
      let u := b+sqrt (2*τ)*|v|; let z := sqrt b • y
      returnHalfVariance d b u τ z ^ n * ‖y‖^j * twoBandDisplacementDensity (sqrt (κ*u)) (-z))
      (clock.prod marks) := by
  classical
  intro clock marks
  let V := (2*π/d)^3
  have hv : 0<V := by dsimp [V]; positivity
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  have hk' : 0<K := by dsimp [K]; positivity
  obtain ⟨C,hC,upper⟩ := switched_return_variance hd
  have ms : MeasurableSet shortDwell := (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (measurable_fst.pow_const 5)))
  have mi : ∀ᵐ x ∂clock.prod marks, x.1∈shortDwell := by
    letI := heat_step_probability hk
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem ms)
  let X := (ℝ×ℝ)×ℝ×Spatial
  let b := fun x : X => if x.1∈shortDwell then x.1.1 else 1
  let τ := fun x : X => if x.1∈shortDwell then x.1.2 else 0
  let u := fun x : X => b x+sqrt (2*τ x)*|x.2.1|
  let z := fun x : X => sqrt (b x) • x.2.2
  have mb : Measurable b := Measurable.ite (measurable_fst ms) (measurable_fst.comp measurable_fst) measurable_const
  have mt : Measurable τ := Measurable.ite (measurable_fst ms) (measurable_snd.comp measurable_fst) measurable_const
  have bp (x) : 0<b x := by by_cases h : x.1∈shortDwell; simpa only [b,if_pos h] using h.1.1; simp [b,h]
  have tp (x) : 0≤τ x := by by_cases h : x.1∈shortDwell; simpa only [τ,if_pos h] using h.2.1.le; simp [τ,h]
  have up (x) : b x≤u x := by dsimp [u]; linarith [mul_nonneg (sqrt_nonneg (2*τ x)) (abs_nonneg x.2.1)]
  have mu : Measurable u := by dsimp [u]; fun_prop
  have mz : Measurable z := by dsimp [z]; fun_prop
  let H := fun x : X => returnHalfVariance d (b x) (u x) (τ x) (z x)
  have mH : Measurable H := by
    apply Measurable.div_const
    apply Measurable.sub
    · exact (variance_measurable hd hv mb bp mz).add (variance_measurable hd hv mu (fun x => (bp x).trans_le (up x)) mz.neg)
    · apply Measurable.const_mul
      apply variance_measurable hd hv (by dsimp [midDepth]; fun_prop) _ mz
      intro x; dsimp [midDepth]; linarith [bp x,up x,tp x]
  have idens := (switched_wedge_integrable 0).const_mul (1/2:ℝ)
  have ir : Integrable (fun q : ℝ×ℝ => q.1^(-(3/2):ℝ)) clock := by
    apply idens.congr; exact ae_of_all _ (fun q => by dsimp; ring)
  have im := (standard_radial_moment n).mul_prod (heat_step_moments hk (2*n+j))
  have major := ((ir.mul_prod im).const_mul (K*C^n))
  let f := fun x : X => (H x)^n*‖x.2.2‖^j*twoBandDisplacementDensity (sqrt (κ*u x)) (-(z x))
  have ig : Integrable f (clock.prod marks) := by
    apply major.mono' (by dsimp [f,twoBandDisplacementDensity]; fun_prop)
    filter_upwards [mi] with x hx
    have cap : b x≤1 := by simpa only [b,if_pos hx] using hx.1.2.le
    have short : τ x≤(b x)^5 := by simpa only [b,τ,if_pos hx] using hx.2.2.le
    have hτ (k : ℕ) (h : k≤5) : τ x ≤ (b x)^k := short.trans (pow_le_pow_of_le_one (bp x).le cap h)
    have gap : (b x-u x)^2=2*τ x*x.2.1^2 := by
      dsimp [u]; rw [sub_add_cancel_left,neg_sq,mul_pow,sq_abs,sq_sqrt (mul_nonneg zero_le_two (tp x))]
    have len : ‖z x‖^2=b x*‖x.2.2‖^2 := by
      dsimp [z]; rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (bp x).le]
    have bound := upper (bp x) cap le_rfl (up x) (tp x) (z x)
    rw [gap,len] at bound
    have algebra : C*(b x*‖x.2.2‖^2)*(2*τ x*x.2.1^2/(b x)^4+τ x/(b x)^3) =
        C*‖x.2.2‖^2*(2*x.2.1^2*(τ x/(b x)^3)+τ x/(b x)^2) := by field_simp [(bp x).ne']
    rw [algebra] at bound
    have simpBound : H x ≤ C*‖x.2.2‖^2*(2*x.2.1^2+1) := by
      apply bound.trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left ((div_le_one (pow_pos (bp x) 3)).mpr (hτ 3 (by decide))) (show 0≤2*x.2.1^2 by positivity),
        (div_le_one (pow_pos (bp x) 2)).mpr (hτ 2 (by decide))]
    have hpos := (fourier_variance_bounds hd (bp x) ((bp x).trans_le (up x)) (tp x) (z x)).1
    have dc := density_cap hk (bp x) (up x) (-(z x))
    have nn : 0≤twoBandDisplacementDensity (sqrt (κ*u x)) (-(z x)) := by unfold twoBandDisplacementDensity; positivity
    have vpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos simpBound n) (pow_nonneg (norm_nonneg x.2.2) j)
    have p := mul_le_mul vpow dc nn (by positivity)
    change ‖(H x)^n*‖x.2.2‖^j*_‖ ≤ K*C^n*(x.1.1^(-(3/2):ℝ)*((2*x.2.1^2+1)^n*‖x.2.2‖^(2*n+j)))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hpos n) (by positivity)) nn)]
    apply p.trans_eq
    change _ * (K*(b x)^(-(3/2):ℝ))=_
    simp only [show b x=x.1.1 from if_pos hx,pow_add,pow_mul,mul_pow]
    ring
  apply ig.congr
  filter_upwards [mi] with x hx
  change x.1∈shortDwell at hx
  simp only [f,H,b,τ,u,z,if_pos hx]

/-- The unmarked short-dwell transverse moment. -/
theorem switched_short_joint {d κ : ℝ} (hd : 0<d) (hk : 0<κ) (n : ℕ) :
    let clock := (volume.prod volume).restrict shortDwell
    let marks := (gaussianReal 0 1).prod (heatStepLaw κ)
    Integrable (fun x : (ℝ×ℝ)×ℝ×Spatial =>
      let b := x.1.1; let τ := x.1.2; let v := x.2.1; let y := x.2.2
      let u := b+sqrt (2*τ)*|v|; let z := sqrt b • y
      returnHalfVariance d b u τ z ^ n * twoBandDisplacementDensity (sqrt (κ*u)) (-z))
      (clock.prod marks) := by
  simpa only [pow_zero,mul_one] using switched_short_chord_moment hd hk n 0

end UV.ClosedReturn

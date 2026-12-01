import UV.ClosedReturnFourier
import UV.ContinueSpectrumFourier

/-! Continuous Euclidean time frequency for two oppositely oriented lifts
on the fixed spatial torus, with the constant spatial mode removed. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory UV.RevisionSpectrum UV.NeutralTipMaxwell UV.SectorPlane
open scoped RealInnerProductSpace
open private midDepth reverse_variance from UV.ClosedReturnFourier

/-- The squared temporal amplitude of a reversed chord. Its two readouts
are real, and their relative time supplies a unit complex phase. -/
def returnSpectrum (p A B τ ν : ℝ) : ℝ :=
  ‖(A:ℂ) - (B:ℂ)*Complex.exp ((ν*τ:ℝ)*Complex.I)‖^2 * (ν^2+p^2)⁻¹

private theorem expand_amplitude (A B v : ℝ) :
    ‖(A:ℂ)-(B:ℂ)*Complex.exp ((v:ℂ)*Complex.I)‖^2 =
      A^2+B^2-2*A*B*cos v := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
  nlinarith only [congrArg (fun x : ℝ => B^2*x) (cos_sq_add_sin_sq v)]

private theorem cosine_full {p : ℝ} (hp : 0<p) (τ : ℝ) :
    (∫ ν : ℝ,cos (ν*τ)*(ν^2+p^2)⁻¹) = π/p*exp (-p*|τ|) := by
  have eqn := congrArg Complex.re (continueCauchyWave_integral hp τ)
  have reInt := integral_re (continueCauchyWave_integrable hp τ)
  simp only [RCLike.re_to_complex] at reInt
  rw [← reInt] at eqn
  simp only [continueCauchyWave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at eqn
  simpa [Complex.exp_re] using eqn

theorem return_spectrum_integral {p : ℝ} (hp : 0<p) (A B τ : ℝ) :
    Integrable (returnSpectrum p A B τ) ∧
    (∫ ν,returnSpectrum p A B τ ν)/(2*π) =
      (A^2+B^2-2*A*B*exp (-p*|τ|))/(2*p) := by
  let G := fun ν : ℝ => (ν^2+p^2)⁻¹
  let H := fun ν : ℝ => cos (ν*τ)*(ν^2+p^2)⁻¹
  have g : Integrable G := continueCauchy_integrable hp
  have h : Integrable H := continueCauchyCos_integrable hp τ
  have zero := cosine_full hp 0
  simp only [mul_zero,cos_zero,one_mul,abs_zero,exp_zero,mul_one] at zero
  have mass : (∫ ν,G ν)=π/p := zero
  have cross : (∫ ν,H ν)=π/p*exp (-p*|τ|) := cosine_full hp τ
  have repr : returnSpectrum p A B τ = fun ν => (A^2+B^2)*G ν-(2*A*B)*H ν := by
    funext ν
    rw [returnSpectrum,expand_amplitude]
    dsimp [G,H]; ring
  rw [repr]
  refine ⟨(g.const_mul _).sub (h.const_mul _),?_⟩
  rw [integral_sub (g.const_mul _) (h.const_mul _),integral_const_mul,integral_const_mul,mass,cross]
  field_simp

/-- Unintegrated transverse spectral density for the oriented return.
The starting-point phase drops out of the squared norm. -/
def returnModeSpectrum (δ : Fin 3 → ℝ) (r u τ : ℝ) (z : Spatial)
    (k : OrderedHopWinding) (ν : ℝ) : ℝ :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else
    returnSpectrum ‖p‖ (exp (-r*‖p‖)) (exp (-u*‖p‖)) τ ν *
      (‖transverse p z‖^2 * ‖segment ⟪p,z⟫‖^2)

set_option maxHeartbeats 1600000 in
theorem return_mode_frequency {d : ℝ} (hd : 0<d) (r u τ : ℝ) (ht : 0≤τ)
    (z : Spatial) (k : OrderedHopWinding) :
    let δ := fun _ : Fin 3 => d
    Integrable (returnModeSpectrum δ r u τ z k) ∧
    (∫ ν,returnModeSpectrum δ r u τ z k ν)/(2*π) =
    (transverseTerm δ r z k + transverseTerm δ u z k -
      2*transverseTerm δ (midDepth r u τ) z k)/2 := by
  intro δ
  by_cases hk : k=0
  · subst k
    simp [show returnModeSpectrum δ r u τ z 0 = fun _ => 0 by funext ν; simp [returnModeSpectrum],transverseTerm,weight]
  let p := ‖orderedTorusMomentum δ k‖
  have hp : 0<p := hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) hk)
  obtain ⟨hi,he⟩ := return_spectrum_integral hp (exp (-r*p)) (exp (-u*p)) τ
  simp only [returnModeSpectrum,if_neg hk,transverseTerm,weight]
  constructor
  · change Integrable (fun ν => returnModeSpectrum δ r u τ z k ν)
    simp only [returnModeSpectrum,if_neg hk]
    exact hi.mul_const _
  rw [integral_mul_const, mul_div_right_comm]
  change _ / (2*π) * _ = _
  rw [he,abs_of_nonneg ht]
  have sq (x : ℝ) : exp (-x*p)^2 = exp (-(2*x*p)) := by
    rw [←exp_nat_mul]; congr 1; push_cast; ring
  have cr : exp (-r*p)*exp (-u*p)*exp (-p*τ)=exp (-(2*(midDepth r u τ)*p)) := by
    rw [←exp_add,←exp_add]; congr 1; unfold midDepth; ring
  simp only [sq]
  rw [show 2*exp (-r*p)*exp (-u*p)*exp (-p*τ) = 2*exp (-(2*(midDepth r u τ)*p)) by rw [←cr]; ring]
  dsimp only [p]
  ring

/-- The absolutely summable integrated physical modes give exactly the
half-variance used by the short-return and divergent-moment estimates. -/
theorem frequency_sum_half_variance {d r u τ : ℝ} (hd : 0<d) (hr : 0<r) (hu : 0<u)
    (ht : 0≤τ) (z : Spatial) :
    let δ := fun _ : Fin 3 => d
    let V := (2*π/d)^3
    let F := fun k => (∫ ν,returnModeSpectrum δ r u τ z k ν)/(2*π)
    Summable F ∧ (∑' k,F k)/(2*V) = returnHalfVariance d r u τ z := by
  intro δ V F
  have hv : 0<V := by dsimp [V]; positivity
  have sm (t : ℝ) (pos : 0<t) := (torus_projection_identity (δ:=δ) hd (fun _ => le_rfl) pos hv z).2.1
  let m := midDepth r u τ
  have hm : 0<m := by dsimp [m,midDepth]; positivity
  have s := ((sm r hr).add (sm u hu)).sub ((sm m hm).mul_left 2)
  have repr : F = fun k => (transverseTerm δ r z k+transverseTerm δ u z k-2*transverseTerm δ m z k)/2 :=
    funext fun k => (return_mode_frequency hd r u τ ht z k).2
  rw [repr]
  refine ⟨s.div_const 2,?_⟩
  rw [tsum_div_const,((sm r hr).add (sm u hu)).tsum_sub ((sm m hm).mul_left 2),
    (sm r hr).tsum_add (sm u hu),tsum_mul_left]
  dsimp only [returnHalfVariance]
  rw [reverse_variance]
  unfold variance
  dsimp only [δ,V,m]
  ring

end UV.ClosedReturn

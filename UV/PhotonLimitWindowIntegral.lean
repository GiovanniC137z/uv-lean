import UV.PhotonLimitWindowPoint

/-! Integrate the two-resolvent bound. The comparison supplies the finite mass, so the only input on support is nonnegativity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

variable (ρ : Measure ℝ) {k δ u a : ℝ}

theorem integrated [IsFiniteMeasure ρ] (hu : 0 < u) (ha : 0 < a)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) :
    u * response ρ u ≤ ρ.real (window a u) + ρ.real univ * a +
      2*(a*u)*response ρ (a*u) := by
  have hi (x : ℝ) (hx : 0 < x) : Integrable (fun s => (x+s)⁻¹) ρ := by
    refine (integrable_const x⁻¹).mono'
      ((by fun_prop : Measurable (fun s => (x+s)⁻¹)).aestronglyMeasurable) ?_
    filter_upwards [hp] with s hs
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_anti₀ hx (by linarith)
  have h1 := (hi u hu).const_mul u
  have h2 := (hi (a*u) (mul_pos ha hu)).const_mul (2*(a*u))
  have hm : MeasurableSet (window a u) := measurableSet_Ioo
  have he := (integrable_const (μ := ρ) (1 : ℝ)).indicator hm
  have hc := integrable_const (μ := ρ) a
  have h := integral_mono_ae h1 ((he.add hc).add h2)
    (hp.mono fun s hs => point hu ha hs)
  simp only [Pi.add_apply] at h
  rw [integral_add (f := fun s => (window a u).indicator (fun _ => (1:ℝ)) s + a)
    (he.add hc) h2,integral_add he hc,integral_indicator hm,setIntegral_const,
    smul_eq_mul,mul_one,integral_const,smul_eq_mul,integral_const_mul,integral_const_mul] at h
  exact h

end UV.PhotonBand.Window

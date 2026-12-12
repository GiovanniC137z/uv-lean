import UV.NativeScore
noncomputable section
namespace UV.NativeScore
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def freeEnergy (μ : Measure Ω) (L : ℂ → ℂ → Ω → ℂ) (z w : ℂ) :=
  -Complex.log (Z μ (L z) w)

/- First derivative in the second source, including a varying boundary law. -/
omit [IsProbabilityMeasure μ] in
theorem first_closed {f : ℂ → Ω → ℂ} {v : Ω → ℂ}
    (hv : ∀ x, HasDerivAt (fun w => f w x) (v x) 0)
    (hi : Integrable (fun x => weight f 0 x*v x) μ)
    (hr : Regular μ (weight f)) (hz : Z μ f 0 ∈ Complex.slitPlane) :
    deriv (fun w => -Complex.log (Z μ f w)) 0 =
      (∫ x, weight f 0 x*v x ∂μ) / Z μ f 0 := by
  have hd : HasDerivAt (Z μ f) (-(∫ x, weight f 0 x*v x ∂μ)) 0 := by
    rw [← integral_neg]
    apply hr _ hi.neg
    intro x
    simpa [weight,Pi.neg_def] using (hv x).neg.cexp
  refine ((hd.clog hz).neg).deriv.trans ?_
  ring

def base (L : ℂ → ℂ → Ω → ℂ) (z : ℂ) := L z 0

theorem closed {L : ℂ → ℂ → Ω → ℂ} {u w : Ω → ℂ} {v : ℂ → Ω → ℂ}
    (h0 : ∀ x, L 0 0 x = 0) (hi : ∀ x, HasDerivAt (fun z => L z 0 x) (u x) 0)
    (hj : ∀ᶠ z in 𝓝 0, ∀ x, HasDerivAt (fun t => L z t x) (v z x) 0)
    (hij : ∀ x, HasDerivAt (fun z => v z x) (w x) 0)
    (hu : Integrable u μ) (hv : ∀ᶠ z in 𝓝 0, Integrable (fun x => weight (L z) 0 x*v z x) μ)
    (hw : Integrable w μ) (hc : Integrable (fun x => v 0 x*u x) μ)
    (hr : Regular μ (weight (base L))) (hs : ∀ᶠ z in 𝓝 0, Regular μ (weight (L z)))
    (hn : Regular μ (fun z x => weight (base L) z x*v z x)) :
    HasDerivAt (fun z => deriv (freeEnergy μ L z) 0)
      ((∫ x, w x ∂μ) - cov μ u (v 0)) 0 := by
  have he : cov μ u (v 0) = cov μ (v 0) u := by
    rw [cov,cov,mul_comm (∫ x, u x ∂μ)]
    simp_rw [mul_comm (u _) (v 0 _)]
  have hb : ∀ x, base L 0 x = 0 := h0
  have h' : Integrable (v 0) μ := by simpa [weight,h0] using hv.self_of_nhds
  rw [he]
  apply (score hb hi hij h' hu hw hc hr hn).congr_of_eventuallyEq
  have hz := (Z_derivative hb hi hu hr).continuousAt
  have ho : Z μ (base L) 0 ∈ Complex.slitPlane := by rw [Z_zero hb]; exact Complex.one_mem_slitPlane
  filter_upwards [hj,hv,hs,hz.eventually (Complex.isOpen_slitPlane.mem_nhds ho)]
    with z h1 h2 h3 h4
  exact first_closed h1 h2 h3 h4

end UV.NativeScore

import UV.ConservationOptical

/-! Characteristic packets localize the cross terms as well as the squares. No assumption about pointwise momentum eigenstates is needed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



omit [CompleteSpace F] in
theorem local_inner (s : Set K) (hs : MeasurableSet s) (f g : Lp F 2 μ) {a b : K → F}
    (hf : (f : K → F)=ᵐ[μ] s.indicator a) (hg : (g : K → F)=ᵐ[μ] s.indicator b) :
    IntegrableOn (fun k => inner ℂ (a k) (b k)) s μ ∧
    inner ℂ f g = ∫ k in s, inner ℂ (a k) (b k) ∂μ := by
  have eq : (fun k => inner ℂ (f k) (g k)) =ᵐ[μ] s.indicator (fun k => inner ℂ (a k) (b k)) := by
    filter_upwards [hf,hg] with k x y
    by_cases h : k ∈ s <;> simp [x,y,h]
  refine ⟨(integrable_indicator_iff hs).mp ((L2.integrable_inner f g).congr eq),?_⟩
  rw [L2.inner_def,integral_congr_ae eq,integral_indicator hs]

omit [CompleteSpace F] in
theorem local_interference (s : Set K) (hs : MeasurableSet s) (f g : Lp F 2 μ) {a b : K → F}
    (hf : (f : K → F)=ᵐ[μ] s.indicator a) (hg : (g : K → F)=ᵐ[μ] s.indicator b) :
    IntegrableOn (fun k => (inner ℂ (a k) (b k)).re) s μ ∧
    (inner ℂ f g).re = ∫ k in s, (inner ℂ (a k) (b k)).re ∂μ := by
  obtain ⟨h,e⟩ := local_inner s hs f g hf hg
  exact ⟨h.re,(congrArg Complex.re e).trans (integral_re h).symm⟩

omit [CompleteSpace F] in
theorem local_forward (s : Set K) (hs : MeasurableSet s) (f g : Lp F 2 μ) {a b : K → F}
    (hf : (f : K → F)=ᵐ[μ] s.indicator a) (hg : (g : K → F)=ᵐ[μ] s.indicator b) :
    IntegrableOn (fun k => 2*(inner ℂ (a k) (b k)).im) s μ ∧
    2*(inner ℂ f g).im = ∫ k in s, 2*(inner ℂ (a k) (b k)).im ∂μ := by
  obtain ⟨h,e⟩ := local_inner s hs f g hf hg
  refine ⟨h.im.const_mul _,?_⟩
  rw [integral_const_mul,e]
  exact congrArg (2 * ·) (integral_im h).symm

end UV.SectorPlane

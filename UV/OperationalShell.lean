import UV.OperationalLocal

/-! The four-dimensional Fourier factor and the positive-sheet selector at a real auxiliary mollifier width. The arrow acts on the spatial components as well as the axial component. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


def complexSelector (σ m h : ℝ) (f : RawProbe) :=
  ∫ q in {q : MassiveMomentum | 0 < σ*q.1}, (shellMollifierDensity h m q : ℂ) * f q

theorem complex_selector_parts (σ m : ℝ) {h : ℝ} (hh : 0 < h) {f : RawProbe}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    complexSelector σ m h f = (selectedShellTest σ h m (Complex.re ∘ f) : ℂ) +
      (selectedShellTest σ h m (Complex.im ∘ f) : ℂ)*Complex.I := by
  have hc : Continuous (shellMollifierDensity h m) := by
    have e : Continuous (fun q : MassiveMomentum => shellSquare q.1 q.2 - m^2) :=
      shellSquare_continuous.sub continuous_const
    exact (continuous_const.mul (continuous_const.div
      ((e.pow 2).add continuous_const) (fun _ => by positivity))).div_const _
  have hi : IntegrableOn (fun q => (shellMollifierDensity h m q : ℂ) * f q)
      {q : MassiveMomentum | 0 < σ*q.1} :=
    ((Complex.continuous_ofReal.comp hc).mul hf).integrable_of_hasCompactSupport
      hs.mul_left |>.integrableOn
  rw [← Complex.re_add_im (complexSelector σ m h f)]
  have hr : (complexSelector σ m h f).re = selectedShellTest σ h m (Complex.re ∘ f) := by
    refine (integral_re hi).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun q => by simp)
  have he : (complexSelector σ m h f).im = selectedShellTest σ h m (Complex.im ∘ f) := by
    refine (integral_im hi).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun q => by simp)
  rw [hr,he]

theorem Plane.complex_selector_limit (d : Plane E) (ε : Evolution) (m : ℝ)
    {f : RawProbe} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun h => complexSelector (d.eta ε) m h f) (𝓝[>] 0)
      (𝓝 (∫ k, f k ∂d.cutMeasure ε m)) := by
  letI := d.cut_locally_finite ε m
  have hi : Integrable f (d.cutMeasure ε m) := hf.integrable_of_hasCompactSupport hs
  have hr := d.routed_shell_test_limit ε m (Complex.continuous_re.comp hf)
    (hs.comp_left Complex.zero_re)
  have he := d.routed_shell_test_limit ε m (Complex.continuous_im.comp hf)
    (hs.comp_left Complex.zero_im)
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul_const Complex.I)
  have hRe : (∫ k, (Complex.re ∘ f) k ∂d.cutMeasure ε m) = (∫ k, f k ∂d.cutMeasure ε m).re :=
    integral_re hi
  have hIm : (∫ k, (Complex.im ∘ f) k ∂d.cutMeasure ε m) = (∫ k, f k ∂d.cutMeasure ε m).im :=
    integral_im hi
  rw [←Complex.re_add_im (∫ k, f k ∂d.cutMeasure ε m),←hRe,←hIm]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (complex_selector_parts _ _ hh hf hs).symm

end UV.SectorPlane

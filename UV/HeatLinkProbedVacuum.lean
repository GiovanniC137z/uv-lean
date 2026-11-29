import UV.HeatLinkMaxwellProbe

/-! Entire dependence on the amplitude of a Schwartz-tested boundary photon
source for the interacting Maxwell vacuum with finite open spinor probes. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.HeatLinkProbe UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMaxwell

theorem open_photon_source (s e : ℝ) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain periodBasis)/(32*π^2*m^2)≤2*q/(d-1)))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace periodBasis))
    {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest) :
    let A := fun z : DepthPoint × Sample => field s z.1 z.2
    let cA := fun z : DepthPoint × Sample => (field_smooth s z.1.property.1 z.2).continuous
    let a := fun z : DepthPoint × Sample => (vacuumDensity periodBasis α m u (A := A) cA basis e z : ℂ) *
      openMinor (width_pos α z.1) hm e (cA z) (field_periodic s z.1 z.2) v w
    let L := fun z : DepthPoint × Sample => photonProbe φ z.2
    let μ := (volume : Measure DepthPoint).prod (commonGaussian 4)
    let F := fun t => ∫ y, a y * Complex.exp (t*(L y:ℂ)) ∂μ
    Differentiable ℂ F ∧ ∀ k, iteratedDeriv k F = fun t => ∫ y, marked a L k t y ∂μ := by
  dsimp only
  let A := fun z : DepthPoint × Sample => field s z.1 z.2
  let cA := fun z : DepthPoint × Sample => (field_smooth s z.1.property.1 z.2).continuous
  let a := fun z : DepthPoint × Sample => (vacuumDensity periodBasis α m u (A := A) cA basis e z : ℂ) *
    openMinor (width_pos α z.1) hm e (cA z) (field_periodic s z.1 z.2) v w
  let L := fun z : DepthPoint × Sample => photonProbe φ z.2
  let μ := (volume : Measure DepthPoint).prod (commonGaussian 4)
  have hweighted (J : Sample → ℂ) (hJ : Integrable J (commonGaussian 4)) :
      Integrable (fun z : DepthPoint × Sample => a z * J z.2) μ :=
    open_source_integrable (A := A) _ periodBasis hm hα hd hq u g huc hz hp hu hg hregime
      (field_joint_measurable s) cA (fun z => field_periodic s z.1 z.2) basis e v w hJ
  have ha : Integrable a μ := by simpa only [mul_one] using hweighted _ (integrable_const (1:ℂ))
  have hcap (c : ℝ) (_ : 0≤c) : Integrable (fun z => ‖a z‖*exp (c*|L z|)) μ := by
    have hi := gaussian_exp_abs (probe_measurable φ) (photon_probe_law φ) c
    have h := hweighted _ (Complex.ofRealCLM.integrable_comp hi)
    simpa only [Complex.ofRealCLM_apply, norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le, L,
      Function.comp_apply] using h.norm
  simpa only [marked,pow_zero,mul_one,a,L,μ,cA,A] using
    source_derivatives ha.aestronglyMeasurable ((probe_measurable φ).comp measurable_snd) hcap

end UV.HeatLinkMaxwell

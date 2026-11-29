import UV.HeatLinkShiftedField
import UV.HeatLinkProbedVacuum

/-! Holomorphic extension in a real transverse background shift amplitude
for the joint open vacuum. The electric coupling is fixed and real. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.HeatLinkProbe UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMaxwell

theorem shift_extension {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (φ : Fin 4 → SchwartzTest) {a : Y × Sample → ℂ} (ha : AEStronglyMeasurable a (μ.prod (commonGaussian 4)))
    (H : ℂ → ℂ) (hH : ∀ z, H z = ∫ y, a y * Complex.exp (z*(photonProbe φ y.2 : ℂ)) ∂μ.prod (commonGaussian 4))
    (hD : Differentiable ℂ H) :
    let G := fun z : ℂ => Complex.exp (-z^2*(shiftNorm (probeWeight φ):ℂ))*H (2*z)
    Differentiable ℂ G ∧ ∀ t : ℝ, G t=∫ y, a (y.1,translateSample φ t y.2) ∂μ.prod (commonGaussian 4) := by
  constructor
  · apply Differentiable.mul (by fun_prop)
    exact hD.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 2*z))
  · intro t
    dsimp only
    rw [joint_shift_integral μ φ t ha,hH,←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change Complex.exp _*(a y*Complex.exp _)=((exp _ : ℝ):ℂ)*a y
    rw [show ∀ x z : ℂ, Complex.exp x*(a y*Complex.exp z)=Complex.exp (x+z)*a y by
      intro x z; rw [Complex.exp_add]; ring,Complex.ofReal_exp]
    push_cast
    congr 2
    ring

theorem open_shift_source (s e : ℝ) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain periodBasis)/(32*π^2*m^2)≤2*q/(d-1)))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace periodBasis))
    {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest) :
    let A := fun z : DepthPoint × Sample => field s z.1 z.2
    let cA := fun z : DepthPoint × Sample => (field_smooth s z.1.property.1 z.2).continuous
    let a := fun z : DepthPoint × Sample => (vacuumDensity periodBasis α m u (A := A) cA basis e z : ℂ) *
      openMinor (width_pos α z.1) hm e (cA z) (field_periodic s z.1 z.2) v w
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ t : ℝ, G t =
      ∫ y, a (y.1,translateSample φ t y.2) ∂(volume : Measure DepthPoint).prod (commonGaussian 4) := by
  intro A cA a
  let μ := (volume : Measure DepthPoint).prod (commonGaussian 4)
  let H := fun z : ℂ => ∫ y, a y * Complex.exp (z*(photonProbe φ y.2:ℂ)) ∂μ
  have hD : Differentiable ℂ H := (open_photon_source s e hm hα hd hq u g huc hz hp hu hg hregime basis v w φ).1
  have hI : Integrable a μ := by
    have hi := open_source_integrable (A := A) (commonGaussian 4) periodBasis hm hα hd hq u g huc hz hp hu hg hregime
      (field_joint_measurable s) cA (fun z => field_periodic s z.1 z.2) basis e v w (integrable_const (1:ℂ))
    simpa only [mul_one] using hi
  exact ⟨_,shift_extension volume φ hI.aestronglyMeasurable H (fun _ => rfl) hD⟩

end UV.HeatLinkMaxwell

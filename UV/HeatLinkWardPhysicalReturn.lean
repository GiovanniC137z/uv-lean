import UV.HeatLinkContinuumFourierReturn
import UV.HeatLinkSourceJets

/-! Actual free inverse and marked Wilson kernels in the continuum
four-dimensional Fourier return. The zero-displacement part of the inverse
is an identity point mass with the physical inverse-mass coefficient. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

local instance instMeasurableSpaceHeatLinkWardPhysicalReturn : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkWardPhysicalReturn : BorelSpace DiracMatrix := ⟨rfl⟩

structure ContinuumLink (n : ℕ) where
  direction : Fin (n+1) → UnitVector OSFourSpace
  external : Fin (n+1) → OSFourSpace

def ContinuumLink.kernel {n : ℕ} (L : ContinuumLink n) (σ : ℝ) (z : OSFourSpace) :=
  (∏ j,chordLeg (L.direction j) (L.external j) 0 z) • spinKernel σ z

def ContinuumLink.vertex {n : ℕ} (L : ContinuumLink n) : Vertex n :=
  ⟨L.direction,fun j => -L.external j,∑ j,L.external j⟩

private theorem link_kernel_continuous {n : ℕ} (L : ContinuumLink n) (σ : ℝ) : Continuous (L.kernel σ) := by
  have hs : Continuous (spinKernel σ) := by
    unfold spinKernel density wilsonHeatWindow diracSlash
    refine Continuous.smul (by fun_prop) (continuous_finset_sum _ fun i _ => ?_)
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).smul continuous_const
  unfold ContinuumLink.kernel
  apply Continuous.smul _ hs
  apply continuous_finset_prod
  intro j _
  unfold chordLeg
  apply Continuous.mul (by fun_prop)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold phase
  fun_prop

private theorem link_kernel_integrable {n : ℕ} (L : ContinuumLink n) {σ : ℝ} (hσ : 0<σ) :
    Integrable (L.kernel σ) := by
  apply (spin_moment hσ (n+1)).mono' (link_kernel_continuous L σ).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [ContinuumLink.kernel,norm_smul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin (n+1), ‖z‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
      let u := L.direction j
      let p := L.external j
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (f := fun t : ℝ => phase p (0+t • z)) (C := (1:ℝ)) (fun t _ => (phase_norm _ _).le)
      simp only [sub_zero,abs_one,mul_one] at h
      simp only [chordLeg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
        ((abs_real_inner_le_norm z u.val).trans_eq (by rw [u.property,mul_one]))
    _ = _ := by simp

theorem continuum_link_symbol {n : ℕ} (L : ContinuumLink n) {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    continuumStepSymbol volume (L.kernel σ) k = L.vertex.contact σ k := by
  have h := straight_chord_fourier hσ L.direction L.external k 0
  have hw (p z : OSFourSpace) : thinPlaneWave p z = phase p z := by
    rw [thinPlaneWave,phase,real_inner_comm p z,mul_comm]
  simp [phase] at h
  unfold continuumStepSymbol ContinuumLink.kernel
  simp_rw [hw,smul_smul]
  refine h.trans ?_
  unfold ContinuumLink.vertex Vertex.contact contactAverage chordShift
  simp only [zero_add,add_assoc]

inductive ContinuumHeatStep where
  | inverse
  | marked {n : ℕ} (L : ContinuumLink n)

/-- The common displacement space keeps the regular part and the atom on
the same step. Lebesgue measure gives zero weight to the atomic location. -/
def ContinuumHeatStep.measure : ContinuumHeatStep → Measure OSFourSpace
  | .inverse => volume + Measure.dirac 0
  | .marked _ => volume

instance (s : ContinuumHeatStep) : SigmaFinite s.measure := by
  cases s <;> dsimp [ContinuumHeatStep.measure] <;> infer_instance

def ContinuumHeatStep.kernel {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) : ContinuumHeatStep → OSFourSpace → DiracMatrix
  | .inverse, z => if z = 0 then (m:ℂ)⁻¹ • (1:DiracMatrix) else regularHeatKernel hσ hm z
  | .marked L, z => L.kernel σ z

def ContinuumHeatStep.symbol (m σ : ℝ) : ContinuumHeatStep → OSFourSpace → DiracMatrix
  | .inverse, k => propagator m σ k
  | .marked L, k => L.vertex.contact σ k

private theorem kernel_measurable {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (s : ContinuumHeatStep) :
    Measurable (s.kernel hm hσ) := by
  cases s with
  | inverse =>
    apply Measurable.ite (measurableSet_singleton (0:OSFourSpace)) measurable_const
    exact regular_heat_kernel_measurable hσ (fun _ => hm) measurable_const measurable_id
  | marked L => exact (link_kernel_continuous L σ).measurable

private theorem atom_separation : ∀ᵐ z ∂(volume : Measure OSFourSpace), z≠0 := by
  apply ae_iff.mpr
  convert measure_singleton (μ := (volume : Measure OSFourSpace)) (0 : OSFourSpace) using 2
  ext x
  simp

private theorem inverse_regular {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    (ContinuumHeatStep.inverse.kernel hm hσ) =ᵐ[volume] regularHeatKernel hσ hm := by
  filter_upwards [atom_separation] with z hz
  exact if_neg hz

private theorem kernel_integrable {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (s : ContinuumHeatStep) :
    Integrable (s.kernel hm hσ) s.measure := by
  cases s with
  | marked L => exact link_kernel_integrable L hσ
  | inverse =>
    apply integrable_add_measure.mpr
    have hK : Integrable (regularHeatKernel hσ hm) := by
      exact ((displacementTransform (normalizedHeatMultiplier hσ hm)).integrable (μ := volume)).smul (((m:ℂ)^2)⁻¹)
    exact ⟨hK.congr (inverse_regular hm hσ).symm, integrable_dirac (enorm_lt_top)⟩

theorem continuum_inverse_or_mark_symbol {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (s : ContinuumHeatStep)
    (k : OSFourSpace) : continuumStepSymbol s.measure (s.kernel hm hσ) k = s.symbol m σ k := by
  cases s with
  | marked L => exact continuum_link_symbol L hσ k
  | inverse =>
    let K := ContinuumHeatStep.inverse.kernel hm hσ
    let μ := ContinuumHeatStep.inverse.measure
    have hK := kernel_integrable hm hσ ContinuumHeatStep.inverse
    have hi : Integrable (fun z => thinPlaneWave k z • K z) μ := hK.norm.mono'
      (((show Continuous (thinPlaneWave k) by unfold thinPlaneWave; fun_prop).measurable.smul
        (kernel_measurable hm hσ _)).aestronglyMeasurable) (ae_of_all _ fun z => by simp [K,norm_smul,wilson_wave_norm])
    obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp hi
    change (∫ z, thinPlaneWave k z • K z ∂(volume+Measure.dirac 0)) = propagator m σ k
    rw [integral_add_measure h₁ h₂, integral_congr_ae
      ((inverse_regular hm hσ).mono fun z hz => congrArg (thinPlaneWave k z • ·) hz),regular_heat_kernel_symbol,
      integral_dirac]
    simp [thinPlaneWave,K,ContinuumHeatStep.kernel,resolventRemainder]

/-- Exact position-space return of the physical, unanchored resolvent
integrand. It applies before conservation of any of the external transfers,
keeps every original unit polarization and includes identity atoms exactly. -/
theorem continuum_physical_wilson_return {n l : ℕ} (L : ContinuumLink n) {m σ : ℝ}
    (hm : 0<m) (hσ : 0<σ) (steps : Fin l → ContinuumHeatStep) (b : OSFourSpace) (q : Fin l → OSFourSpace) :
    (((2*π)^4)⁻¹ : ℝ) • (∫ p, (L.vertex.contact σ (p+b) *
      normalOrderedWord (fun j => (steps j).symbol m σ (p+q j))).trace) =
      ∫ d, thinPlaneWave b (-(∑ j,d j)) * (∏ j,thinPlaneWave (q j) (d j)) *
        (L.kernel σ (-(∑ j,d j)) * normalOrderedWord (fun j => (steps j).kernel hm hσ (d j))).trace
        ∂Measure.pi (fun j => (steps j).measure) := by
  have hi : Integrable (continuumStepSymbol volume (L.kernel σ)) := by
    rw [show continuumStepSymbol volume (L.kernel σ) = L.vertex.contact σ from funext (continuum_link_symbol L hσ)]
    exact (continuum_contact σ hσ _).2.1
  have h := continuum_rooted_spin_return (L.kernel σ) (fun j => (steps j).kernel hm hσ)
    (fun j => (steps j).measure) (link_kernel_continuous L σ) (link_kernel_integrable L hσ) hi
    (fun j => kernel_measurable hm hσ (steps j)) (fun j => kernel_integrable hm hσ (steps j)) b q
  simpa only [continuum_link_symbol L hσ,continuum_inverse_or_mark_symbol hm hσ] using h

end UV.HeatLinkMarks

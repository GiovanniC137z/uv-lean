import UV.ClosedFinishPreparation
import UV.SelectionFinishField

/-! Full ordered Dyson expansion in the active-exchange sector with
constant endpoint waves. The outer integrals are taken after performing
the finite list of Wilson readouts in one Maxwell vacuum. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

open UV.WilsonCharge

variable {d T κ:ℝ} {h:ℕ}

abbrev Vacuum := Measure (CurrentSpace→ℝ)
def IsSlabVacuum (μ : Vacuum) := IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance CurrentSpace).family

theorem slab_vacuum_exists : ∃ μ : Vacuum, IsSlabVacuum μ := by
  obtain ⟨μ,H,_⟩ := selection_joint_realization CurrentSpace
  exact ⟨μ,H⟩

def fieldReadout (μ : Vacuum) (hd:0<d) (τ:Fin h→ℝ) (e:ℝ) (q:SlabMarks T) : ℝ :=
  ((exp (-(e^2*pathGauss d τ q)):ℂ) *
    ∫ X,∏ i,Complex.exp (((e*X (pathCurrent hd τ i q):ℝ):ℂ)*Complex.I) ∂μ).re

theorem field_readout (μ : Vacuum) (vac : IsSlabVacuum μ) (hd:0<d)
    (τ:Fin h→ℝ) (e:ℝ) (q:SlabMarks T) :
    fieldReadout μ hd τ e q = selectionGaussian (pathCurrent hd τ) (pathGauss d τ) e q := by
  rw [fieldReadout,selection_joint_current μ vac (fun i => pathCurrent hd τ i q),
    ←Complex.ofReal_mul,Complex.ofReal_re,←exp_add,selection_gaussian_value]
  unfold halfEnergy
  congr 1
  ring

theorem field_transfer (μ : Vacuum) (vac : IsSlabVacuum μ)
    (hT:0<T) (hd:0<d) (hk:0<κ) (τ:Fin h→ℝ) {u:ℝ} (hu:0≤u) :
    (∫ q,fieldReadout μ hd τ (sqrt u) q ∂slabMarksLaw hT hk d) =
      costTransform u (pathKernel hT hd hk h τ) := by
  simp_rw [field_readout μ vac]
  rw [path_gaussian_identity hT hd hk,sq_sqrt hu]

def comparisonTerm (μ : Vacuum) (hT:0<T) (hd:0<d) (hk:0<κ) (g u:ℝ) (h:ℕ) :=
  sign g*g^h*∫ τ in (fun t:Fin h→ℝ => T • t) '' directionalOrderedSet h,
    selectionSlotReadout h * ∫ q, fieldReadout μ hd τ (sqrt u) q ∂slabMarksLaw hT hk d

def neutralComparison (μ : Vacuum) (hT:0<T) (hd:0<d) (hk:0<κ) (g M Ms u:ℝ) :=
  exp (-(T*(M+Ms))) * ∑' h,comparisonTerm μ hT hd hk g u h

theorem comparison_terms (μ : Vacuum) (vac:IsSlabVacuum μ)
    (hT:0<T) (hd:0<d) (hk:0<κ) (g:ℝ) {u:ℝ} (hu:0≤u) (h:ℕ) :
    comparisonTerm μ hT hd hk g u h =
      selectionDysonTerm g T u (pathKernel hT hd hk h) := by
  simp only [comparisonTerm,field_transfer μ vac hT hd hk _ hu,selectionDysonTerm]

theorem comparison_summable (μ : Vacuum) (vac:IsSlabVacuum μ)
    (hT:0<T) (hd:0<d) (hk:0<κ) (g:ℝ) {u:ℝ} (hu:0≤u) :
    Summable (fun h => ‖comparisonTerm μ hT hd hk g u h‖) := by
  simp_rw [comparison_terms μ vac hT hd hk g hu]
  exact selection_dyson_summable g hT hu _

theorem comparison_full_transfer (μ : Vacuum) (vac:IsSlabVacuum μ)
    (hT:0<T) (hd:0<d) (hk:0<κ) (g M Ms:ℝ) :
    EqOn (neutralComparison μ hT hd hk g M Ms)
      (fun u => slabAmplitude g T (T*(M+Ms)) u (fun n => pathKernel hT hd hk (2*n+1))) (Ici 0) := by
  intro u hu
  rw [←selection_dyson_eq g M Ms hT (pathKernel hT hd hk) hu]
  simp only [neutralComparison,comparison_terms μ vac hT hd hk g hu,selectionDyson]

end UV.SeamResummed

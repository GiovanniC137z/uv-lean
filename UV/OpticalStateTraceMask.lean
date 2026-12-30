import UV.OpticalStateTraceVariation

/-! A bounded measurable multiplier may depend on all remaining graph variables. It preserves the normal endpoint laws and the original constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : State → State → Z → ℂ} {ρ σ : State →L[ℂ] State}
  {d e : Preparation} {D C : ℝ}
open ContinuousLinearMap
namespace Ends
variable (A : Ends μ F)
variable {g : Z → ℂ} (m : Measurable g) (p : ∀ z, ‖g z‖ ≤ 1)

def mask (g : Z → ℂ) (F : State → State → Z → ℂ) (v w : State) (z : Z) :=
  g z * F v w z

def masked : Ends μ (mask g F) where
  left := A.left
  right := A.right
  left_q := A.left_q
  right_q := A.right_q
  factor z := g z * A.factor z
  eq v w z := by rw [mask,A.eq]; ring
  int v w := (A.int v w).bdd_mul m.aestronglyMeasurable ⟨1,p⟩

include A m p in
theorem mask_bound (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖)) (v w : State) :
    (∫ z, ‖mask g F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖) := by
  refine (integral_mono ((A.masked m p).int v w).norm (A.int v w).norm (fun z => ?_)).trans (h v w)
  change ‖g z * F v w z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (p z)

include m p in
theorem mask_trace [SFinite μ]
    (hd : Integrable (d.folded F) (Measure.count.prod μ)) :
    Integrable (d.folded (mask g F)) (Measure.count.prod μ) :=
  hd.bdd_mul (m.comp measurable_snd).aestronglyMeasurable ⟨1,fun z => p z.2⟩

omit [MeasurableSpace Z] in
theorem mask_kernel (d : Preparation) (F : State → State → Z → ℂ) (g : Z → ℂ) (z : Z) :
    kernel d (mask g F) z = g z * kernel d F z := by
  unfold kernel mask
  rw [integral_const_mul]

include A m p in
theorem masked_variation [SFinite μ] (hD : 0 ≤ D)
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (hp : ρ.IsPositive) (hq : σ.IsPositive) (rd : Represents d.v ρ) (re : Represents e.v σ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ))
    {J : Type} (c : NuclearCost J (ρ - σ) C) :
    ‖∫ z, g z * (kernel d F z - kernel e F z) ∂μ‖ ≤ D*C := by
  have u := mask_trace m p hd
  have v := mask_trace m p he
  have r := (A.masked m p).variation hD (A.mask_bound m p h) hp hq rd re u v c
  rw [integral_prod_symm _ u,integral_prod_symm _ v] at r
  have a : Integrable (kernel d F) μ := hd.integral_prod_right
  have b : Integrable (kernel e F) μ := he.integral_prod_right
  simp_rw [mul_sub]
  rw [integral_sub (a.bdd_mul m.aestronglyMeasurable ⟨1,p⟩)
    (b.bdd_mul m.aestronglyMeasurable ⟨1,p⟩)]
  simp_rw [← mask_kernel]
  exact r

end Ends

end UV.OpticalMoment.StateTrace

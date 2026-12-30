import UV.OpticalStateTraceForm

/-! The same signed sum is obtained after restricting to any measurable event of the common graph variables. Thus the column sums agree almost everywhere, even for s-finite carrier laws. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : State → State → Z → ℂ}

namespace Ends
variable (A : Ends μ F)

def onEvent (s : Set Z) : Ends (μ.restrict s) F where
  left := A.left
  right := A.right
  left_q := A.left_q.mono_left Measure.restrict_le_self.absolutelyContinuous
  right_q := A.right_q.mono_left Measure.restrict_le_self.absolutelyContinuous
  factor := A.factor
  eq := A.eq
  int v w := (A.int v w).integrableOn

def kernel (d : Preparation) (F : State → State → Z → ℂ) (z : Z) :=
  ∫ i, F (d.v i) (d.v i) z ∂Measure.count

variable [SFinite μ] {ρ : State →L[ℂ] State} {d e : Preparation}

theorem on_event_integrable (s : Set Z)
    (h : Integrable (d.folded F) (Measure.count.prod μ)) :
    Integrable (d.folded F) (Measure.count.prod (μ.restrict s)) := by
  have hs := (Measure.prod_restrict (μ := (Measure.count : Measure ℕ)) (ν := μ) univ s)
  rw [Measure.restrict_univ] at hs
  rw [hs]
  exact h.integrableOn

include A in
theorem same_kernel {D : ℝ}
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (rd : Represents d.v ρ) (re : Represents e.v ρ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ)) :
    kernel d F =ᵐ[μ] kernel e F := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hd.integral_prod_right
    he.integral_prod_right ?_
  intro s _ _
  have hd' := on_event_integrable s hd
  have he' := on_event_integrable s he
  have h' (v w : State) : (∫ z in s, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖) :=
    (setIntegral_le_integral (A.int v w).norm (ae_of_all _ fun _ => norm_nonneg _)).trans (h v w)
  have k := (A.onEvent s).independent h' d e rd re hd' he'
  rw [integral_prod_symm _ hd',integral_prod_symm _ he'] at k
  exact k

theorem sums (hd : Integrable (d.folded F) (Measure.count.prod μ)) :
    ∀ᵐ z ∂μ, Summable (fun i => ‖F (d.v i) (d.v i) z‖) ∧
      HasSum (fun i => F (d.v i) (d.v i) z) (kernel d F z) := by
  filter_upwards [hd.prod_left_ae] with z hi
  have hs := integrable_count_iff.mp hi
  refine ⟨hs,?_⟩
  have eq : kernel d F z = ∑' i, F (d.v i) (d.v i) z := by
    change (∫ i, d.folded F (i,z) ∂Measure.count) = _
    rw [integral_countable' hi]
    simp only [count_real_singleton,one_smul,Preparation.folded]
  rw [eq]
  exact hs.of_norm.hasSum

end Ends

end UV.OpticalMoment.StateTrace

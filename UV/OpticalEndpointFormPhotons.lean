import UV.OpticalEndpointFormCylinder
import UV.OpticalEndpointFormExtend

/-! The photon-number representation is onto the entire equal-time Gaussian Hilbert space. The vacuum is the constant function one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

theorem total:(Submodule.span ℂ (range (vector (I:=I)))).topologicalClosure=⊤:=by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [eq_bot_iff]
  intro u b
  have h:∀ k,⟪vector k,u⟫=0:=fun k=>(Submodule.mem_orthogonal _ u).mp b _
    (Submodule.subset_span (mem_range_self k))
  change u=0
  exact cylinders_total (fun s a=>tensor_zero h s s a (fun _ hi p=>False.elim (p hi)))

def basis (I:Type) [DecidableEq I]:HilbertBasis (I→₀ℕ) ℂ (Field I):=
  HilbertBasis.mk vector_orthonormal total.ge

theorem basis_vector (k:I→₀ℕ):basis I k=vector k:=by rw [basis,HilbertBasis.coe_mk]

theorem number_polynomial (k:I→₀ℕ):
    ⇑(basis I k) =ᵐ[white I] fun x=>∏ i∈k.support,
      (((rootHermite (k i)).eval (x i):ℝ):ℂ)/(factorialRoot (k i):ℂ):=by
  rw [basis_vector,vector]
  have a:∀ᵐ x ∂white I,∀ i∈k.support, (factorialRoot (k i):ℂ)*mode (k i) (x i)=
      (((rootHermite (k i)).eval (x i):ℝ):ℂ):=
    (eventually_all_finset k.support).mpr fun i _=>coordinate i (root_gaussian_basis_exists.choose_spec _)
  filter_upwards [a,tensor_ae k.support (fun i=>mode (k i))] with x h b
  rw [b]
  exact Finset.prod_congr rfl fun i hi=>
    (eq_div_iff (Complex.ofReal_ne_zero.mpr (factorialRoot_pos _).ne')).mpr
      ((mul_comm ..).trans (h i hi))

theorem ground:⇑(basis I 0) =ᵐ[white I] fun _=>1:=by
  simpa using number_polynomial (0:I→₀ℕ)

end Oscillator
end Band

end UV.WilsonForm

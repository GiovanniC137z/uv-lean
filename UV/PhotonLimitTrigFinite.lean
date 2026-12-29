import UV.PhotonLimitReadings
import UV.PhotonLimitCutPositive

/-! Arbitrary finite linear combinations of Weyl observables have exactly the reflected Gram form. The two states share a probability space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule

open UV.OpticalMoment Magnetic
namespace State
variable (X Y:State D F)


def reflectedValue (a:C(Space F,ℂ)):=∫ ω,X.atSample a ω*conj (Y.atSample a ω) ∂D.μ
def PositivePair:Prop:=∀ (I:Type) [Fintype I] (f:I→F),
  Good (fun i j=>∫ ω,X.atSample (coordinate (f i)) ω*conj (Y.atSample (coordinate (f j)) ω) ∂D.μ)

omit [Module ℝ F] [TopologicalSpace F] in
theorem polynomial {a:C(Space F,ℂ)} (u:a∈span ℂ (range coordinate)):
    ∃ I:Type,∃ _:Fintype I,∃ f:I→F,∃ z:I→ℂ,
      ∀ y,a y=∑ i,z i*coordinate (f i) y:=by
  induction u using span_induction with
  | mem a t =>
    obtain ⟨f,rfl⟩:=t
    exact ⟨Unit,inferInstance,fun _=>f,fun _=>1,fun _=>by simp⟩
  | zero => exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun _=>by simp⟩
  | add a b _ _ l r =>
    obtain ⟨I,i,f,z,p⟩:=l
    obtain ⟨J,j,g,w,q⟩:=r
    exact ⟨I⊕J,inferInstance,Sum.elim f g,Sum.elim z w,fun x=>by
      simp only [ContinuousMap.add_apply,p,q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]⟩
  | smul c a _ t =>
    obtain ⟨I,i,f,z,p⟩:=t
    exact ⟨I,i,f,fun i=>c*z i,fun x=>by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,p,Finset.mul_sum,mul_assoc]⟩

theorem product_int (a b:C(Space F,ℂ)):
    Integrable (fun ω=>X.atSample a ω*conj (Y.atSample b ω)) D.μ:=by
  refine Integrable.of_bound ((X.test_m a).mul (Complex.continuous_conj.measurable.comp (Y.test_m b))).aestronglyMeasurable
    (‖a‖*‖b‖) ?_
  filter_upwards with ω
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul (a.norm_coe_le_norm _) (b.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

end State

end Testing
end UV.PhotonLimit

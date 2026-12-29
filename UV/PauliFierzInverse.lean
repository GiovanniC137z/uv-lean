import UV.PauliFierzState

/-! The inclusion of the closed form domain yields the positive inverse. A dense range gives the single-valued self-adjoint graph. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (J:Y →L[ℂ] X)
def inverse : X →L[ℂ] X := J.comp (adjoint J)
theorem inverse_pos : (inverse J).IsPositive:=isPositive_self_comp_adjoint J
theorem inverse_norm {c:ℝ} (hc:0<c) (h:‖J‖≤(√c)⁻¹):‖inverse J‖≤c⁻¹:=by
  refine (J.opNorm_comp_le (adjoint J)).trans ?_
  rw [adjoint.norm_map]
  refine (mul_self_le_mul_self (norm_nonneg _) h).trans_eq ?_
  rw [←mul_inv,mul_self_sqrt hc.le]

variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A)
theorem of_factor (A:X →L[ℂ] X)
    (e:∀ v,A v=J (adjoint J v)) {c:ℝ} (hc:0<c) (h:∀ v,‖J v‖≤(√c)⁻¹*‖v‖):
    A.IsPositive ∧ ‖A‖≤c⁻¹:=by
  have he:A=inverse J:=ContinuousLinearMap.ext e
  rw [he]
  exact ⟨inverse_pos J,inverse_norm J hc (opNorm_le_bound _ (by positivity) h)⟩

include a
theorem swap (z w:X):⟪A z,w⟫=⟪z,A w⟫:=a.isSymmetric z w

theorem self_adjoint (z w:X):
    (∀ u y,A y=u→⟪z,y⟫=⟪w,u⟫)↔ A w=z:=by
  constructor
  · intro h
    apply ext_inner_right ℂ
    intro y
    rw [swap a w y]
    exact (h _ y rfl).symm
  · rintro rfl _ y rfl
    exact a.isSymmetric w y

theorem injective (d:DenseRange A) : Function.Injective A:=by
  intro y w h
  apply ext_inner_right ℂ
  have t:(fun u:X=>⟪y,u⟫)=(fun u=>⟪w,u⟫):=by
    refine d.equalizer (by fun_prop) (by fun_prop) ?_
    funext z
    simp only [Function.comp_apply,←swap a,h]
  exact congrFun t

end UV.PauliFierz.Spectral

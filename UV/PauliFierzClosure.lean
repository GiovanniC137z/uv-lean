import UV.PauliFierzForm
import UV.NeutralTipHeatIncrement

/-! Closed energy space obtained from the graph norm. The adjoint of its inclusion is computed on the entire physical core. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open ContinuousLinearMap
def dom := (LinearMap.range (B.feature x e)).topologicalClosure
instance dom_closed : IsClosed (B.dom x e:Set Values) := isClosed_closure
instance dom_complete : CompleteSpace (B.dom x e) := (dom_closed B x e).completeSpace_coe

def init (z:D) : B.dom x e :=
  ⟨B.feature x e z,subset_closure (show B.feature x e z ∈ range (B.feature x e) from ⟨z,rfl⟩)⟩

theorem init_dense : DenseRange (B.init x e) := by
  intro y
  rw [closure_subtype]
  change y.val ∈ closure (Subtype.val '' range (B.init x e))
  rw [show Subtype.val '' range (B.init x e) = range (B.feature x e) from by
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨u,rfl⟩,rfl⟩]
  exact y.property

def incl : B.dom x e →L[ℂ] Fock :=
  (√(B.shift x e))⁻¹ • (PiLp.proj 2 _ none).comp (B.dom x e).subtypeL

theorem incl_init (z:D):B.incl x e (B.init x e z)=embed z:=by
  change (√(B.shift x e))⁻¹ • embed (√(B.shift x e) • z)=_
  rw [←Complex.coe_smul (√(B.shift x e)),map_smul,Complex.coe_smul,inv_smul_smul₀ (sqrt_pos_of_pos (B.shift_pos x e)).ne']

theorem incl_norm:‖B.incl x e‖≤(√(B.shift x e))⁻¹:=by
  apply opNorm_le_bound _ (inv_nonneg.mpr (sqrt_nonneg _))
  intro z
  change ‖(√(B.shift x e))⁻¹ • z.val none‖≤_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z.val _) (by positivity)

theorem adj_init (z:D) : adjoint (𝕜:=ℂ) (B.incl x e) (embed (B.H x e z))=B.init x e z:=by
  apply ext_inner_left ℂ
  have h: (fun y:B.dom x e=>⟪y,adjoint (𝕜:=ℂ) (B.incl x e) (embed (B.H x e z))⟫) =
      (fun y:B.dom x e=>⟪y,B.init x e z⟫):=by
    refine (B.init_dense x e).equalizer (by fun_prop) (by fun_prop) ?_
    funext w
    simp only [Function.comp_apply,adjoint_inner_right,incl_init]
    exact (B.feature_ip x e w z).symm
  exact congrFun h

end Charge

end UV.PauliFierz

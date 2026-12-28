import UV.PairDiracSector

/-! At an arbitrary diagonal root x, the transfer q is the column
increment, so the incoming plane character has exponent −i⟨q,y⟩.
After removing its constant the Fourier walk acts by the difference
of the original character and the character at the root. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [DecidableEq ι]

def character (q y : Momentum) : ℂ := Complex.exp (-Complex.I*(⟪q,y⟫:ℂ))

theorem source_phase (q x y : Momentum) :
    character q (x+y)-character q x=character q x*(character q y-1) := by
  rw [character,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]
  unfold character
  ring

theorem marked_action (S : Finset ι) (q : ι → Momentum) {i : ι} (hi : i∈S)
    (x y k : Momentum) (U : Spin) :
    character (q i) x • walk S q i (fun p => character p y • U) k =
      ((character (q i) (x+y)-character (q i) x)*character k y) • U := by
  have he : character (k+q i) y=character k y*character (q i) y := by
    rw [character,inner_add_left,Complex.ofReal_add,mul_add,Complex.exp_add]
    rfl
  rw [walk,if_pos hi,he,←sub_smul,smul_smul,source_phase]
  congr 1
  ring

variable (S : Finset ι) (x : Data ι) (t : ℝ)

def rootedBoundary (s : Bool) (w : ℝ) := multiplier s w •
  ∫ k,jet (w,s) (pol x) (dressed x t) S packet S k

theorem rim_at_root (s : Bool) :
    Integrable (fun k => ∫ w,lineTerm .closed (pol x) (dressed x t) S k s w) ∧
      (∫ k,∫ w,lineTerm .closed (pol x) (dressed x t) S k s w) =
        ∫ w,rootedBoundary S x t s w := by
  let u := fun (_ : ℝ) => pol x
  let q := fun (_ : ℝ) => dressed x t
  have hn (i) : ‖pol x i‖≤1 := (x.1 i).property.le
  have hi : Integrable (bareSide u q S s 0) (volume.prod volume) :=
    fiber_int (bare_uniform (u:=u) (q:=q) s S (fun _ => continuous_const)
      (fun _ => hn) (fun _ => continuous_const)) 0
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ k,∫ w,bareSide u q S s 0 (w,k))=_
  rw [←integral_prod_symm _ hi,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (∫ k,multiplier s w • jet (w,s) (pol x) (dressed x t) ∅ packet S k)=_
  rw [integral_smul,gauge_at_root hn]
  rfl

theorem diagonal_replacement (z : Momentum) :
    (∏ i∈S,character (transfers x i) z) • (∫ k,chargeRow S x t k)=
      (∏ i∈S,character (transfers x i) z) • denomC⁻¹ •
        ((∫ w,rootedBoundary S x t false w)-(∫ w,rootedBoundary S x t true w)) := by
  unfold chargeRow rowValue
  rw [integral_smul,integral_sub (rim_at_root S x t false).1 (rim_at_root S x t true).1,
    (rim_at_root S x t false).2,(rim_at_root S x t true).2]

end UV.PairPlane.Diagonal

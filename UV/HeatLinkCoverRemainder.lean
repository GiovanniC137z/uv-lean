import UV.HeatLinkCoverSkew
import UV.MagneticRemainder

/-! The continuous part of a massive inverse is represented by a direct hop and an L² row–inverse–column pairing. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
namespace Kernel
variable (K : Kernel μ)
variable [SFinite μ]
variable (h : K.Anti) {v : ℝ} (hv : 0 < v)

def inv := massiveInverse hv (K.skew h)

theorem inv_size : ‖K.inv h hv‖ ≤ v⁻¹ := inverse_bound hv _

theorem shift_eq : massShift v K.op = v • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)+K.op := by
  rw [massShift,Complex.coe_smul]; rfl

theorem inv_left (f : Lp ℂ 2 μ) :
    K.inv h hv (massShift v K.op f) = f := (inverse_identities hv _ f).1

theorem inv_right (f : Lp ℂ 2 μ) :
    massShift v K.op (K.inv h hv f) = f := (inverse_identities hv _ f).2

theorem split_inv : K.inv h hv - v⁻¹ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
    -(v⁻¹^2) • K.op + v⁻¹^2 • (K.op * K.inv h hv * K.op) := by
  apply magnetic_resolvent_remainder _ _ hv.ne'
  · rw [←K.shift_eq]
    exact ContinuousLinearMap.ext (K.inv_right h hv)
  · rw [←K.shift_eq]
    exact ContinuousLinearMap.ext (K.inv_left h hv)

def sandwich (x y : X) := inner ℂ (K.row x) (K.inv h hv (K.col y))

def rest (x y : X) := ((v⁻¹^2 : ℝ) : ℂ) * (-K.val x y + K.sandwich h hv x y)

theorem sandwich_coe (x : X) :
    (fun y => K.sandwich h hv x y) =ᵐ[μ]
      fun y => conj ((K.op.adjoint ((K.inv h hv).adjoint (K.row x))) y) := by
  let g := (K.inv h hv).adjoint (K.row x)
  rw [K.skew h]
  filter_upwards [K.op_coe g,Lp.coeFn_neg (K.op g)] with y hy hz
  change _ = conj ((-K.op g) y)
  rw [hz,Pi.neg_apply,hy,map_neg,inner_conj_symm,sandwich,col,map_neg,inner_neg_right]
  rw [←ContinuousLinearMap.adjoint_inner_left]

theorem rest_coe (x : X) :
    ∃ r : Lp ℂ 2 μ, (fun y => K.rest h hv x y) =ᵐ[μ] (fun y => conj (r y)) ∧
      ∀ f : Lp ℂ 2 μ, inner ℂ r f =
        ((v⁻¹^2 : ℝ):ℂ) * (-inner ℂ (K.row x) f +
          inner ℂ (K.row x) (K.inv h hv (K.op f))) := by
  let g := K.op.adjoint ((K.inv h hv).adjoint (K.row x))
  let r := -K.row x + g
  let a := ((v⁻¹^2 : ℝ):ℂ)
  refine ⟨a • r,?_,?_⟩
  · filter_upwards [K.sandwich_coe h hv x,K.row_coe x,Lp.coeFn_neg (K.row x),
      Lp.coeFn_add (-K.row x) g,Lp.coeFn_smul a r] with y hs hy hn ha hr
    rw [rest,hr,Pi.smul_apply,smul_eq_mul,map_mul,hs]
    simp only [r,a,ha,Pi.add_apply,hn,Pi.neg_apply,hy,Complex.conj_ofReal,map_add,map_neg,
      starRingEnd_self_apply,g]
  intro f
  simp only [r,g,a,inner_smul_left,Complex.conj_ofReal,inner_add_left,inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left]

end Kernel

end UV.SlabPhoton.Cover

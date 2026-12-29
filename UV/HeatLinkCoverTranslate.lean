import UV.HeatLinkCoverAction

/-! Equivariance of massive kernels for measure-preserving changes of variables, with pointwise identities at the endpoint labels. -/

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

structure Symmetry where
  shift : X ≃ᵐ X
  mp : MeasurePreserving shift μ μ
  holds : ∀ x y, K.val (shift x) (shift y) = K.val x y

namespace Symmetry
variable {K} (s : K.Symmetry) (h : K.Anti) {v : ℝ} (hv : 0<v)

def pull (f : Lp ℂ 2 μ) := Lp.compMeasurePreserving s.shift s.mp f

theorem pull_coe (f : Lp ℂ 2 μ) :
    (s.pull f : X → ℂ) =ᵐ[μ] fun x => f (s.shift x) :=
  Lp.coeFn_compMeasurePreserving f s.mp

theorem rows (x : X) (f : Lp ℂ 2 μ) :
    inner ℂ (K.row x) (s.pull f) = inner ℂ (K.row (s.shift x)) f := by
  rw [row_eval,row_eval,←s.mp.integral_comp' (fun y => K.val (s.shift x) y * f y)]
  apply integral_congr_ae
  filter_upwards [s.pull_coe f] with y hy
  rw [s.holds,hy]

theorem column (y : X) : s.pull (K.col (s.shift y)) = K.col y := by
  apply Lp.ext
  have c := s.mp.quasiMeasurePreserving.ae (K.row_coe (s.shift y))
  have n := s.mp.quasiMeasurePreserving.ae (Lp.coeFn_neg (K.row (s.shift y)))
  filter_upwards [s.pull_coe (K.col (s.shift y)),c,n,K.row_coe y,Lp.coeFn_neg (K.row y)]
    with x hx h₁ h₂ h₃ h₄
  rw [hx,col,h₂,Pi.neg_apply,h₁,s.holds,col,h₄,Pi.neg_apply,h₃]

variable [SFinite μ]

theorem shifted (v : ℝ) (f : Lp ℂ 2 μ) :
    massShift v K.op (s.pull f) = s.pull (massShift v K.op f) := by
  apply Lp.ext
  unfold massShift
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  have m := s.mp.quasiMeasurePreserving
  filter_upwards [Lp.coeFn_add ((v:ℂ) • s.pull f) (K.op (s.pull f)),
    m.ae (Lp.coeFn_add ((v:ℂ) • f) (K.op f)),Lp.coeFn_smul (v:ℂ) (s.pull f),
    m.ae (Lp.coeFn_smul (v:ℂ) f),s.pull_coe ((v:ℂ) • f + K.op f),s.pull_coe f,
    m.ae (K.op_coe f),K.op_coe (s.pull f)] with x hx hy hs ht hz hf hk hj
  rw [hz,hx,hy,Pi.add_apply,Pi.add_apply,hs,ht,Pi.smul_apply,Pi.smul_apply,hf,hk,hj,s.rows x]

theorem inverse (f : Lp ℂ 2 μ) :
    s.pull (K.inv h hv f) = K.inv h hv (s.pull f) := by
  rw [←K.inv_left h hv (s.pull (K.inv h hv f)),s.shifted,K.inv_right]

theorem periodic (x y : X) :
    K.rest h hv (s.shift x) (s.shift y) = K.rest h hv x y := by
  rw [rest,rest,s.holds,sandwich,sandwich,←s.rows,s.inverse,s.column]

end Symmetry
end Kernel

end UV.SlabPhoton.Cover

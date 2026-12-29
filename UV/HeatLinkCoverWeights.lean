import UV.HeatLinkCoverAction

/-! A bounded multiplier transports rows and equations between two integral kernels. No small-charge or small-background assumption enters the identities. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Weight (X : Type) [MeasurableSpace X] where
  val : X → ℂ
  measurable : Measurable val
  finite : ∃ c : ℝ, ∀ x, ‖val x‖ ≤ c

namespace Weight
variable (w : Weight X)

theorem mem (f : Lp ℂ 2 μ) : MemLp (fun x => w.val x*f x) 2 μ := by
  obtain ⟨c,h⟩ := w.finite
  exact (Lp.memLp f).of_le_mul (w.measurable.mul
    (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)))

def act (f : Lp ℂ 2 μ) := (w.mem f).toLp _

theorem act_coe (f : Lp ℂ 2 μ) : (w.act f : X → ℂ) =ᵐ[μ] fun x => w.val x*f x :=
  (w.mem f).coeFn_toLp

def Moves (K J : Kernel μ) : Prop := ∀ x y, J.val x y*w.val y = w.val x*K.val x y

variable {w} {K J : Kernel μ} (a : w.Moves K J)
include a

theorem Moves.row (x : X) (f : Lp ℂ 2 μ) :
    inner ℂ (J.row x) (w.act f) = w.val x * inner ℂ (K.row x) f := by
  rw [Kernel.row_eval,Kernel.row_eval,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [w.act_coe f] with y hy
  rw [hy,←mul_assoc,a x y,mul_assoc]

variable [SFinite μ]

theorem Moves.mass (v : ℝ) (f : Lp ℂ 2 μ) :
    massShift v J.op (w.act f) = w.act (massShift v K.op f) := by
  apply Lp.ext
  unfold massShift
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_add ((v:ℂ) • w.act f) (J.op (w.act f)),
    Lp.coeFn_add ((v:ℂ) • f) (K.op f),Lp.coeFn_smul (v:ℂ) (w.act f),
    Lp.coeFn_smul (v:ℂ) f, w.act_coe ((v:ℂ) • f + K.op f), w.act_coe f, K.op_coe f,
    J.op_coe (w.act f)] with x hx hy hs ht hz hf hk hj
  rw [hz,hx,hy,Pi.add_apply,Pi.add_apply,hs,ht,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,hf,hk,hj,a.row x]
  ring

theorem Moves.solve {v : ℝ} (hv : 0 < v) (h : K.Anti) (y : X) :
    massShift v J.op (w.act (K.inv h hv (K.col y))) = w.act (K.col y) := by
  rw [a.mass,K.inv_right]

end Weight

end UV.SlabPhoton.Cover

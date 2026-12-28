import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A strongly continuous family of linear isometries acting on Hilbert-valued L² functions. This construction keeps the original base measure and the complete internal space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]

structure Family (X E : Type) [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  op : X → E →L[ℂ] E
  norm : ∀ x u,‖op x u‖=‖u‖
  continuous : Continuous (fun p : X × E => op p.1 p.2)

variable (μ : Measure X) (F : Family X E)

theorem Family.mem (f : Lp E 2 μ) : MemLp (fun x => F.op x (f x)) 2 μ := by
  apply (Lp.memLp f).norm.mono'
  · exact F.continuous.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.prodMk (Lp.memLp f).1)
  exact ae_of_all _ fun x => (F.norm x (f x)).le

def Family.apply (f : Lp E 2 μ) := (F.mem μ f).toLp _

theorem Family.eval (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ,F.apply μ f x = F.op x (f x) := (F.mem μ f).coeFn_toLp

def Family.lift : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ where
  toFun := F.apply μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [F.eval μ (f+g),F.eval μ f,F.eval μ g,Lp.coeFn_add f g,
      Lp.coeFn_add (F.apply μ f) (F.apply μ g)] with x h h₁ h₂ h₃ h₄
    rw [h,h₄,Pi.add_apply,h₁,h₂,h₃,Pi.add_apply,map_add]
  map_smul' a f := by
    change F.apply μ (a • f) = a • F.apply μ f
    apply Lp.ext
    filter_upwards [F.eval μ (a • f),F.eval μ f,Lp.coeFn_smul a f,
      Lp.coeFn_smul a (F.apply μ f)] with x h h₁ h₂ h₃
    rw [h,h₂,Pi.smul_apply,map_smul,h₃,Pi.smul_apply,h₁]
  norm_map' f := by
    change ‖(F.mem μ f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp,Lp.norm_def (f:=f)]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun x => F.norm _ _))

theorem Family.lift_eval (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ,F.lift μ f x = F.op x (f x) := F.eval μ f

theorem Family.pairing (f h : Lp E 2 μ) :
    ⟪h,F.lift μ f⟫_ℂ = ∫ x,⟪h x,F.op x (f x)⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.lift_eval μ f] with x hx
  rw [hx]

end UV.MassShell
import UV.ZeroShellVolume
import UV.ZeroShellRotation
import UV.ZeroShellPullback
import UV.ZeroShellBundle
import UV.ZeroMassSupport

/-! The interacting, massive Poincaré action in velocity coordinates. At velocity v the translation character uses the positive square root of the full mass square. The inverse frame transformation acts on every rest coordinate. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 1800000

abbrev Packets := Lp Internal 2 shellMeasure

def shift (A : Lorentz) : Packets →ₗᵢ[ℂ] Packets :=
  Lp.compMeasurePreservingₗᵢ ℂ _ A.back.invariant

theorem shift_eval (A : Lorentz) (f : Packets) :
    ∀ᵐ v ∂shellMeasure,shift A f v = f (A.back.act v) :=
  Lp.coeFn_compMeasurePreserving _ _

variable {gap : ℝ} (D : Massive Internal gap)

def Massive.scalarSpin :=
  ∀ R : Rot,Commute D.base (internal R).toContinuousLinearMap

theorem Massive.exchangeRotation (h : D.scalarSpin) (R : Rot) (t : ℝ) (x : Internal) :
    internal R (D.U t x) = D.U t (internal R x) :=
  DFunLike.congr_fun (D.commute t (h R)).eq.symm x

theorem continuous_apply_pair {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] (f : X → Y → Z)
    (h : Continuous (fun p : X × Y => f p.1 p.2)) {a : T → X} {b : T → Y}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => f (a t) (b t)) :=
  h.comp (ha.prodMk hb)

theorem varying_roll {Z : Type*} [TopologicalSpace Z] (A : Lorentz)
    {v : Z → Vel} (hv : Continuous v) :
    Continuous (fun p : Z × Spatial => roll A (v p.1) p.2) :=
  continuous_apply_pair (roll A) (roll_cont A) (hv.comp continuous_fst) continuous_snd

theorem rotate_state_cont (A : Lorentz) :
    Continuous (fun p : Vel × Internal => internal (rotation A p.1) p.2) :=
  internal_cont (fun p : Vel × Internal => rotation A p.1)
    (varying_roll (Z:=Vel × Internal) A continuous_fst) (f:=Prod.snd) continuous_snd

def Massive.boost (a : W) (A : Lorentz) : Family Vel Internal where
  op v := (D.U (form a v.val)).comp (internal (rotation A.back v)).toContinuousLinearMap
  norm v x := by
    change ‖D.U _ (internal _ x)‖=_
    rw [D.isometry,LinearIsometry.norm_map]
  continuous := by
    have ht : Continuous (fun p : Vel × Internal => form a p.1.val) :=
      form_cont.comp (show Continuous (fun p : Vel × Internal => (a,p.1.val)) by fun_prop)
    change Continuous (fun p : Vel × Internal => D.U (form a p.1.val) (internal (rotation A.back p.1) p.2))
    exact continuous_apply_pair (fun t u => D.U t u) D.action_cont ht (rotate_state_cont A.back)

def Massive.act (a : W) (A : Lorentz) : Packets →ₗᵢ[ℂ] Packets :=
  ((D.boost a A).lift shellMeasure).comp (shift A)

theorem Massive.act_eval (a : W) (A : Lorentz) (f : Packets) :
    ∀ᵐ v ∂shellMeasure,D.act a A f v =
      D.U (form a v.val) (internal (rotation A.back v) (f (A.back.act v))) := by
  filter_upwards [(D.boost a A).lift_eval shellMeasure (shift A f),shift_eval A f] with v h k
  rw [k] at h
  exact h

theorem Massive.trans_eval (a : W) (f : Packets) :
    ∀ᵐ v ∂shellMeasure,D.act a standard f v = D.U (form a v.val) (f v) := by
  filter_upwards [D.act_eval a standard f] with v h
  rw [h,pull_id (rotation standard.back v) (roll_standard v)]
  rfl

theorem Massive.identity (f : Packets) : D.act 0 standard f=f := by
  apply Lp.ext
  filter_upwards [D.trans_eval 0 f] with v h
  rw [h,show form 0 v.val=0 by simp [form],D.unit]

end UV.MassShell
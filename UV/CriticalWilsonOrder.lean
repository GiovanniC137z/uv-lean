import UV.CriticalWilsonMixed

/-! Jointly continuous mixed derivatives, with the electric derivatives taken on either side of the finite-dimensional variations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
variable {L:List (I→ℝ)} {f g p q:(I→ℝ)→ℝ→ℂ} {n:ℕ}

theorem mixed_add (l:List E) {a b:E→ℂ} (s:ContDiff ℝ ∞ a) (t:ContDiff ℝ ∞ b):
    mixed l (fun x=>a x+b x)=fun x=>mixed l a x+mixed l b x:=by
  induction l generalizing a b with
  | nil=>rfl
  | cons u l ih=>
    rw [mixed,mixed,mixed]
    have e (x:E):fderiv ℝ (fun y=>a y+b y) x u=fderiv ℝ a x u+fderiv ℝ b x u:=by
      exact congrArg (fun z:E→L[ℝ] ℂ=>z u) (fderiv_add (s.differentiable (by simp) x)
        (t.differentiable (by simp) x))
    simp_rw [e]
    exact ih (Variation.scalar_jet s u) (Variation.scalar_jet t u)

structure MixedOrder (L:List E) (f g:E→ℝ→ℂ) (n:ℕ):Prop where
  smooth:∀ e:ℝ,ContDiff ℝ ∞ (fun x=>iteratedDeriv n (f x) e)
  order:∀ e:ℝ,mixed L (fun x=>iteratedDeriv n (f x) e)=fun x=>iteratedDeriv n (g x) e
  joint:Continuous (fun z:E×ℝ=>iteratedDeriv n (g z.1) z.2)

theorem MixedOrder.add (a:MixedOrder L f g n) (b:MixedOrder L p q n)
    (u:∀ x,ContDiff ℝ n (f x)) (v:∀ x,ContDiff ℝ n (g x))
    (c:∀ x,ContDiff ℝ n (p x)) (d:∀ x,ContDiff ℝ n (q x)):
    MixedOrder L (fun x=>f x+p x) (fun x=>g x+q x) n:=by
  have e (x:E) (y:ℝ):iteratedDeriv n (f x+p x) y=iteratedDeriv n (f x) y+iteratedDeriv n (p x) y:=
    iteratedDeriv_add (u x).contDiffAt (c x).contDiffAt
  have m (x:E) (y:ℝ):iteratedDeriv n (g x+q x) y=iteratedDeriv n (g x) y+iteratedDeriv n (q x) y:=
    iteratedDeriv_add (v x).contDiffAt (d x).contDiffAt
  constructor
  · intro y;simp only [e];exact (a.smooth y).add (b.smooth y)
  · intro y
    simp only [e,m]
    rw [mixed_add _ (a.smooth y) (b.smooth y),a.order,b.order]
  · simp only [m];exact a.joint.add b.joint


end UV.CriticalWilson

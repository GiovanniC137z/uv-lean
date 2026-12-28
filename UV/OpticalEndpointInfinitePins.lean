import UV.OpticalEndpointInfiniteWilson

/-! The open scalar primitive at either endpoint is charged to the same frequency certificate. The time need not be integrated. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

def pinned (τ : K.Path × X→ℝ) (A B : List (Fin n)) (q : K.Point Unit) : ℂ :=
  let t:=K.M.clip (τ (q.1.1,q.1.2.1))
  K.tips false A q.1.1 q.1.2.1 t q.1.2.2*K.tips true B q.1.1 q.1.2.1 t q.1.2.2

def pinSide (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) : Side ℝ Unit n where
  labels := A
  d _ i z := ‖K.face e p x t i z‖ₑ^2
  meas i := (K.M.view_m (p:=fun _=>p) (t:=fun _=>t) (k:=fun _=>K.k x i) (ν:=fun q : Unit × ℝ=>q.2)
    measurable_const measurable_const measurable_const measurable_snd (K.M.slice n)
    (K.openAt e i) (K.kind i) e).enorm.pow_const (2:ℕ)

theorem pin_small (e : Bool) (A : List (Fin n)) {p : K.Path} (hp : K.M.inside p) (x : X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) K.M.T) :
    (K.pinSide e A p x t).small (volume : Measure ℝ) (Measure.dirac ()) (K.cost.pay K.pr p) :=
  ae_of_all _ fun _ i _=>K.M.view_square (K.M.slice_pos n) (K.M.slice_le n)
    (K.openAt e i) (K.kind i) e hp ht (K.k x i)

theorem endpoints {τ : K.Path × X→ℝ} (h : Measurable τ) (A B : List (Fin n)) :
    K.Block false A B (Measure.dirac ()) (K.pinned τ A B) := by
  have m : Measurable (fun q : K.Point Unit=>K.M.clip (τ (q.1.1,q.1.2.1))) :=
    K.M.clip_m.comp (h.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst))
  refine ⟨(K.tips_m measurable_fst.fst measurable_fst.snd.fst m measurable_fst.snd.snd false A).mul
    (K.tips_m measurable_fst.fst measurable_fst.snd.fst m measurable_fst.snd.snd true B),Power.const 2 (by norm_num),?_⟩
  intro p hp x
  let t := K.M.clip (τ (p,x))
  have ht : t ∈ Icc (0:ℝ) K.M.T := K.M.clip_in _
  have c : (∫⁻ _ : Unit, (1:ℝ≥0∞) ∂Measure.dirac ())≤1 := by simp
  have w:=paid_visit (K.pinSide false A p x t) (K.pinSide true B p x t) (w:=fun _=>1)
    measurable_const c (K.pin_small _ _ hp x ht) (K.pin_small _ _ hp x ht)
  rw [mul_one] at w
  rw [pay_const,ENNReal.ofReal_ofNat]
  refine ⟨_,w,fun z=>ae_of_all _ fun _=>?_⟩
  change ∀ _ : Spatial, ‖K.tips false A p x t z*K.tips true B p x t z‖ₑ≤
    1*root ((K.side false A p x).pay t z*(K.side true B p x).pay t z)
  rw [one_mul]
  exact fun _=>K.tips_bound A B p x t z

end Fiber

end ContinuousLoop

end UV.OpticalMoment

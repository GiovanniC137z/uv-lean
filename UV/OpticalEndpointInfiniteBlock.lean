import UV.OpticalEndpointInfiniteFiber

/-! Products of charged factors under one continuous spatial trace integral. Exactly one translated Gaussian is needed per closed trace. -/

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

def spend (a : Bool) (f : Spatial→ℂ) (w : ℝ≥0∞) : Prop :=
  if a then (∫⁻ k,‖f k‖ₑ ∂(volume : Measure Spatial))≤w else ∀ k,‖f k‖ₑ≤w

theorem spend_mul {a : Bool} {f g : Spatial→ℂ} {u v : ℝ≥0∞}
    (m : Measurable f) (h : spend a f u) (q : spend false g v) :
    spend a (fun k=>f k*g k) (u*v) := by
  have b : ∀ k,‖g k‖ₑ≤v:=q
  cases a
  · have l : ∀ k,‖f k‖ₑ≤u:=h
    change ∀ k,‖f k*g k‖ₑ≤u*v
    intro k
    rw [enorm_mul]
    exact mul_le_mul' (l k) (b k)
  · have r : (∫⁻ k,‖f k‖ₑ ∂(volume : Measure Spatial))≤u:=h
    change (∫⁻ k,‖f k*g k‖ₑ ∂(volume : Measure Spatial))≤u*v
    simp only [enorm_mul]
    refine le_trans ?_ (mul_le_mul' r (le_refl v))
    rw [←lintegral_mul_const _ m.enorm]
    exact lintegral_mono (fun k=>mul_le_mul' le_rfl (b k))

theorem spend_const {a : Bool} {f : Spatial→ℂ} {u : ℝ≥0∞} (m : Measurable f) (h : spend a f u) (c : ℂ)
    {w : ℝ≥0∞} (b : ‖c‖ₑ≤w) :
    spend a (fun k=>f k*c) (u*w) :=
  spend_mul (g:=fun _=>c) m h (show ∀ _ : Spatial,‖c‖ₑ≤w from fun _=>b)

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Block (a : Bool) (l r : List (Fin n)) (ν : Measure Y) [SFinite ν]
    (F : K.Point Y→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : K.Path,K.M.inside p→∀ x : X,
    ∃ W : Y→Modes ℝ n→ℝ≥0∞, Word (volume : Measure ℝ) (K.cost.pay K.pr p) l r (K.cost.pay P p) ν W ∧
      ∀ z,∀ᵐ y ∂ν,spend a (fun k=>F ((p,x,z),y,k)) (W y z)

variable {K} {F : K.Point Y→ℂ} {A : K.Point Z→ℂ} {a : Bool}

theorem Block.join (h : K.Block a l r ν F) (g : K.Block false j k ρ A) :
    K.Block a (l++j) (r++k) (ν.prod ρ)
      (fun q : K.Point (Y×Z)=>F (q.1,q.2.1.1,q.2.2)*A (q.1,q.2.1.2,q.2.2)) := by
  obtain ⟨m,P,hP⟩:=h
  obtain ⟨d,Q,hQ⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd))).mul
    (d.comp (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))),
    P.times Q,?_⟩
  intro p hp x
  obtain ⟨W,w,f⟩:=hP p hp x
  obtain ⟨U,u,v⟩:=hQ p hp x
  rw [pay_times]
  refine ⟨_,w.join u,?_⟩
  intro z
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ρ)).ae (f z),
    (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ρ)).ae (v z)] with y b c
  exact spend_mul (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) b c

theorem Block.attach (h : K.Block a l r ν F) (G : K.cost.Mask (fun q : K.Point Y=>q.1.1)) :
    K.Block a l r ν (fun q=>F q*G.value q) := by
  obtain ⟨m,P,hP⟩:=h
  refine ⟨m.mul G.m,G.order.times P,?_⟩
  intro p hp x
  obtain ⟨W,w,f⟩:=hP p hp x
  rw [pay_times]
  refine ⟨_,w.fixed (K.cost.pay G.order p),?_⟩
  intro z
  filter_upwards [f z] with y h
  rw [mul_comm]
  exact spend_mul (g:=fun k=>G.value ((p,x,z),y,k))
    (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) h
    (show ∀ k,‖G.value ((p,x,z),y,k)‖ₑ≤K.cost.pay G.order p from fun k=>G.local_bound _ hp)

end Fiber

end ContinuousLoop

end UV.OpticalMoment

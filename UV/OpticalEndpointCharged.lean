import UV.OpticalEndpointWord
import UV.OpticalEndpointRates

/-! Keep one spatial mode as a carrier variable. Local factors give uniform bounds, and exactly one other factor in a trace or packet pairing pays the counting measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)

def spend (a : Bool) (f : Site→ℂ) (w : ℝ≥0∞) : Prop :=
  if a then (∫⁻ k,‖f k‖ₑ ∂Measure.count)≤w else ∀ k,‖f k‖ₑ≤w

theorem spend_mul {a : Bool} {f g : Site→ℂ} {u v : ℝ≥0∞}
    (h : spend a f u) (q : spend false g v) :
    spend a (fun k=>f k*g k) (u*v) := by
  have b : ∀ k,‖g k‖ₑ≤v:=q
  cases a
  · have l : ∀ k,‖f k‖ₑ≤u:=h
    change ∀ k,‖f k*g k‖ₑ≤u*v
    intro k
    rw [enorm_mul]
    exact mul_le_mul' (l k) (b k)
  · have r : (∫⁻ k,‖f k‖ₑ ∂Measure.count)≤u:=h
    change (∫⁻ k,‖f k*g k‖ₑ ∂Measure.count)≤u*v
    rw [lintegral_count] at r ⊢
    simp only [enorm_mul]
    refine le_trans ?_ (mul_le_mul' r (le_refl v))
    rw [←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun k=>mul_le_mul' le_rfl (b k))

theorem spend_const {a : Bool} {f : Site→ℂ} {u : ℝ≥0∞} (h : spend a f u) (c : ℂ)
    {w : ℝ≥0∞} (b : ‖c‖ₑ≤w) :
    spend a (fun k=>f k*c) (u*w) :=
  spend_mul (g:=fun _=>c) h (show ∀ _ : Site,‖c‖ₑ≤w from fun _=>b)

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Block (a : Bool) (l r : List (Fin n)) (ν : Measure Y) [SFinite ν]
    (F : M.Point X Y n→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : M.Path,M.inside p→∀ x : X,
    ∃ W : Y→Modes4 n→ℝ≥0∞, Word beamLaw (M.pay M.lineCost p) l r (M.pay P p) ν W ∧
      ∀ z,∀ᵐ y ∂ν,spend a (fun k=>F ((p,x,z),y,k)) (W y z)

variable {M} {F : M.Point X Y n→ℂ} {A : M.Point X Z n→ℂ} {a : Bool}

theorem Block.join (h : M.Block a l r ν F) (g : M.Block false j k ρ A) :
    M.Block a (l++j) (r++k) (ν.prod ρ)
      (fun q : M.Point X (Y×Z) n=>F (q.1,q.2.1.1,q.2.2)*A (q.1,q.2.1.2,q.2.2)) := by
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
  exact spend_mul b c

theorem Block.attach (h : M.Block a l r ν F) (G : M.Mask (fun q : M.Point X Y n=>q.1.1)) :
    M.Block a l r ν (fun q=>F q*G.value q) := by
  obtain ⟨m,P,hP⟩:=h
  refine ⟨m.mul G.m,G.order.times P,?_⟩
  intro p hp x
  obtain ⟨W,w,f⟩:=hP p hp x
  rw [pay_times]
  refine ⟨_,w.fixed (M.pay G.order p),?_⟩
  intro z
  filter_upwards [f z] with y h
  rw [mul_comm]
  exact spend_mul (g:=fun k=>G.value ((p,x,z),y,k)) h
    (show ∀ k,‖G.value ((p,x,z),y,k)‖ₑ≤M.pay G.order p from fun k=>G.local_bound _ hp)

end Model

end UV.OpticalMoment

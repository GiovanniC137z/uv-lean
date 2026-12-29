import UV.OpticalEndpointInfiniteBlock

/-! Finite tensor products keep the normal path and all frequency labels coupled. Open lines allow an arbitrary measurable fixed or packet carrier. -/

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

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Diagram (l r : List (Fin n)) (ν : Measure Y) (F : K.Base × Y→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : K.Path,K.M.inside p→∀ x : X,
    Chart (volume : Measure ℝ) (K.cost.pay K.pr p) l r (K.cost.pay P p) ν (fun z y=>F ((p,x,z),y))

theorem identity_line :
    K.Diagram ([] : List (Fin n)) [] (Measure.dirac ()) (fun _ : K.Base × Unit=>1) := by
  refine ⟨measurable_const,Power.unit,?_⟩
  intro p _ _
  rw [pay_one]
  refine ⟨measurable_const,?_⟩
  exact ((empty_word (volume : Measure ℝ) (K.cost.pay K.pr p) n).2).mono
    (by simp only [enorm_one,lintegral_const]; exact measurable_const)
    (fun _=>by simp) le_rfl

theorem combine {F : K.Base × Y→ℂ} {A : K.Base × Z→ℂ}
    (h : K.Diagram l r ν F) (g : K.Diagram j k ρ A) :
    K.Diagram (l++j) (r++k) (ν.prod ρ)
      (fun q : K.Base × Y × Z=>F (q.1,q.2.1)*A (q.1,q.2.2)) := by
  obtain ⟨m,P,b⟩:=h
  obtain ⟨e,Q,c⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (e.comp (measurable_fst.prodMk measurable_snd.snd)),P.times Q,?_⟩
  intro p hp x
  rw [pay_times]
  exact (b p hp x).join (c p hp x)

theorem opened {F : K.Point Y→ℂ} (h : K.Block true l r ν F) :
    K.Diagram l r (ν.prod (volume : Measure Spatial)) F := by
  obtain ⟨m,P,b⟩:=h
  refine ⟨m,P,?_⟩
  intro p hp x
  obtain ⟨W,w,a⟩:=b p hp x
  exact open_word w
    (m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)) a

theorem open_at {F : K.Point Y→ℂ} (h : K.Block false l r ν F)
    {s : K.Base × Y→Spatial} (hs : Measurable s) :
    K.Diagram l r ν (fun q=>F (q.1,q.2,s q)) := by
  obtain ⟨m,P,b⟩:=h
  have g : Measurable (fun q : K.Base × Y=>F (q.1,q.2,s q)) :=
    m.comp (measurable_fst.prodMk (measurable_snd.prodMk hs))
  refine ⟨g,P,?_⟩
  intro p hp x
  obtain ⟨W,w,a⟩:=b p hp x
  have e := g.comp ((measurable_const (a:=p)).prodMk (measurable_const (a:=x) |>.prodMk
    (measurable_fst (β:=Y) (α:=Modes ℝ n))) |>.prodMk measurable_snd)
  refine ⟨e,w.2.mono e.enorm.lintegral_prod_right' ?_ le_rfl⟩
  intro z
  refine lintegral_mono_ae ?_
  filter_upwards [a z] with y h
  exact (show ∀ k,‖F ((p,x,z),y,k)‖ₑ≤W y z from h) _

end Fiber

end ContinuousLoop

end UV.OpticalMoment

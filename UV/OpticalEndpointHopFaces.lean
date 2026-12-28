import UV.OpticalEndpointHopUniform
import UV.OpticalEndpointHopDiagonal

/-! Each cut time can carry an arbitrary set of marks in both photon orientations. No endpoint here is shifted to the other side of the cut. -/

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
variable (M : Model false)
open Hopping
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def staticSide (B:Bundle n) (p:M.Path) (h:Gap.envelope p≠⊤) : Side Beam Unit n where
  labels := B.ids
  d _ i := M.majorBeam p h (B.tip i)
  meas i := (M.majorBeam_m p h (B.tip i)).comp measurable_snd

theorem static_small (B:Bundle n) {p:M.Path} (hi:M.inside p) (h:Gap.envelope p≠⊤) :
    (M.staticSide B p h).small beamLaw (Measure.dirac ()) (M.radiation p) :=
  ae_of_all _ fun _ i _=>M.majorBeam_total hi h (B.tip i)

theorem static_cover (B:Bundle n) {p:M.Path} (hi:M.inside p) (h:Gap.envelope p≠⊤)
    (u:∀ i∈B.ids,boundaryTip (B.tip i)) (e:Bool) {t:ℝ} (a:t∈Icc 0 M.T) (z:Modes4 n) :
    ‖M.tips e B p t z‖ₑ^2 ≤ (M.staticSide B p h).pay () z := by
  rw [M.tips_sq]
  simp only [side,Side.pay,staticSide,factors]
  revert u
  induction B.ids with
  | nil=>simp
  | cons i l ih=>
    intro u
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul' (M.majorBeam_square hi h (u i (by simp)) e a (z i))
      (ih (fun j hj=>u j (List.mem_cons_of_mem _ hj)))

structure Shore (X Y:Type) [MeasurableSpace X] [MeasurableSpace Y] (n:ℕ) where
  main : M.Half X Y n
  extra : Bundle n
  physical : ∀ i∈extra.ids,boundaryTip (extra.tip i)

namespace Shore
variable {M} (F:M.Shore X Y n)

def value (e:Bool) (q:M.Point X Y n) (t:ℝ) :=
  F.main.value e q t*M.tips (!e) F.extra q.1.1 (M.clip t) q.1.2.2

theorem measurable (e:Bool) : Measurable (Function.uncurry (F.value e)) :=
  (F.main.measurable e).mul (M.tips_m measurable_fst.fst.fst (M.clip_m.comp measurable_snd)
    measurable_fst.fst.snd.snd (!e) F.extra)

theorem bounded (e:Bool) (q:M.Point X Y n) (h:M.inside q.1.1) :
    proper (F.value e q) := by
  obtain ⟨_,C,c⟩:=F.main.bounded e q h
  obtain ⟨D,d⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (M.tips_c (!e) F.extra q.1.1 q.1.2.2).continuousOn (s:=Icc 0 M.T)
  have m : Measurable (F.value e q):=by
    change Measurable (Function.uncurry (F.value e) ∘ fun t:ℝ=>(q,t))
    exact (F.measurable e).comp (measurable_prodMk_left (x:=q))
  refine ⟨m,C*D,fun t=>?_⟩
  rw [value,norm_mul]
  exact mul_le_mul (c t) (d _ (M.clip_in t)) (norm_nonneg _) ((norm_nonneg _).trans (c t))

theorem allocated (e:Bool) (q:M.Point X Y n) (h:M.inside q.1.1)
    (g:Gap.envelope q.1.1≠⊤) {P:Power} (c:M.pay F.main.power q.1.1≤M.pay P q.1.1) :
    ∀ᵐ t ∂M.slab,‖F.value e q t‖ₑ^2≤
      M.tariff P q.1.1 t*(M.side e F.main.ends q.1.1).pay t q.1.2.2*
        (M.staticSide F.extra q.1.1 g).pay () q.1.2.2 := by
  filter_upwards [F.main.allocated e q h c] with t a
  rw [value,enorm_mul,mul_pow]
  exact mul_le_mul' a (M.static_cover F.extra h g F.physical (!e) (M.clip_in t) _)
end Shore

end Model

end UV.OpticalMoment

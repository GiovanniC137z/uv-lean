import UV.OpticalEndpointUnsplit

/-! Canonical endpoint phases at either boundary, and elementary photon packets that need no additional hop integral. The sampling time is independent of the paired photon frequencies. -/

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

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def pinned (τ : M.Path × X→ℝ) (A B : Bundle n) (q : M.Point X Unit n) : ℂ :=
  let t:=M.clip (τ (q.1.1,q.1.2.1))
  M.tips false A q.1.1 t q.1.2.2*M.tips true B q.1.1 t q.1.2.2

def pinSide (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) : Side Beam Unit n where
  labels := A.ids
  d _ i z := ‖M.beamEnd e p t z (A.tip i)‖ₑ^2
  meas i := (M.beam_m (p:=fun _=>p) (t:=fun _=>t) (z:=fun q : Unit × Beam=>q.2)
    measurable_const measurable_const measurable_snd (A.tip i) e).enorm.pow_const (2:ℕ)

theorem pin_small (e : Bool) (A : Bundle n) {p : M.Path} (hp : M.inside p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    (M.pinSide e A p t).small beamLaw (Measure.dirac ()) (M.pay M.lineCost p) :=
  ae_of_all _ fun _ i _=>M.beam_cost hp ht (A.tip i) e

theorem endpoints {τ : M.Path × X→ℝ} (h : Measurable τ) (A B : Bundle n) :
    M.Block false A.ids B.ids (Measure.dirac ()) (M.pinned τ A B) := by
  have m : Measurable (fun q : M.Point X Unit n=>M.clip (τ (q.1.1,q.1.2.1))) :=
    M.clip_m.comp (h.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst))
  refine ⟨(M.tips_m measurable_fst.fst m measurable_fst.snd.snd false A).mul
    (M.tips_m measurable_fst.fst m measurable_fst.snd.snd true B),Power.const 2 (by norm_num),?_⟩
  intro p hp x
  let t := M.clip (τ (p,x))
  have ht : t ∈ Icc (0:ℝ) M.T := M.clip_in _
  have c : (∫⁻ _ : Unit, (1:ℝ≥0∞) ∂Measure.dirac ())≤1 := by simp
  have w:=paid_visit (M.pinSide false A p t) (M.pinSide true B p t) (w:=fun _=>1)
    measurable_const c (M.pin_small _ _ hp ht) (M.pin_small _ _ hp ht)
  rw [mul_one] at w
  rw [pay_const,ENNReal.ofReal_ofNat]
  refine ⟨_,w,fun z=>ae_of_all _ fun _=>?_⟩
  change ∀ _ : Site, ‖M.tips false A p t z*M.tips true B p t z‖ₑ≤
    1*root ((M.side false A p).pay t z*(M.side true B p).pay t z)
  rw [one_mul]
  exact fun _=>M.tips_bound A B p t z

end Model

end UV.OpticalMoment

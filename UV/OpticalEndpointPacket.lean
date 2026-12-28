import UV.OpticalEndpointUnsplit

/-! Exact momentum conservation at an elementary charged line can translate either packet. Two square-summable endpoint profiles pay the spatial sum without a trace frequency or a smoothing visit. -/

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

structure Profile where
  f : Site→ℂ
  square : Summable (fun k=>‖f k‖^2)

namespace Profile
def mass (v : Profile) := ∑' k,‖v.f k‖^2
theorem nn (v : Profile) : 0≤v.mass := tsum_nonneg fun _=>sq_nonneg _

theorem shifted (v w : Profile) (a b : Equiv.Perm Site) :
    (∫⁻ k,‖v.f (a k)*w.f (b k)‖ₑ ∂Measure.count)≤ENNReal.ofReal (v.mass+w.mass) := by
  have sv : Summable (fun k=>‖v.f (a k)‖^2) :=v.square.comp_injective a.injective
  have sw : Summable (fun k=>‖w.f (b k)‖^2) :=w.square.comp_injective b.injective
  have s : Summable (fun k=>‖v.f (a k)‖^2+‖w.f (b k)‖^2) := sv.add sw
  have e : v.mass+w.mass=∑' k, (‖v.f (a k)‖^2+‖w.f (b k)‖^2) := by
    rw [sv.tsum_add sw]
    exact congrArg₂ (·+·) (a.tsum_eq (fun k=>‖v.f k‖^2)).symm (b.tsum_eq (fun k=>‖w.f k‖^2)).symm
  rw [e,lintegral_count,ENNReal.ofReal_tsum_of_nonneg (fun k=>add_nonneg (sq_nonneg _) (sq_nonneg _)) s]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [←ofReal_norm_eq_enorm,norm_mul]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (‖v.f (a k)‖-‖w.f (b k)‖),sq_nonneg ‖v.f (a k)‖,sq_nonneg ‖w.f (b k)‖]

end Profile

structure Translation (X : Type) [MeasurableSpace X] (n : ℕ) where
  e : M.Base X n→Equiv.Perm Site
  m : Measurable (fun q : M.Base X n × Site=>e q.1 q.2)

def translate {u : M.Base X n→Site} (h : Measurable u) : M.Translation X n where
  e q:=Equiv.addRight (u q)
  m := measurable_snd.add (h.comp measurable_fst)

def packets (v w : Profile) (a b : M.Translation X n) (q : M.Point X Unit n) :=
  v.f (a.e q.1 q.2.2)*w.f (b.e q.1 q.2.2)

theorem elementary (v w : Profile) (a b : M.Translation X n) :
    M.Block true [] [] (Measure.dirac ()) (M.packets v w a b) := by
  let P:=Power.const (v.mass+w.mass) (add_nonneg v.nn w.nn)
  have m (v : Profile) (a : M.Translation X n) :
      Measurable (fun q : M.Point X Unit n=>v.f (a.e q.1 q.2.2)) :=
    (measurable_of_countable v.f).comp (a.m.comp (measurable_fst.prodMk measurable_snd.snd))
  refine ⟨(m v a).mul (m w b),P,?_⟩
  intro p _ x
  have h:=(empty_word beamLaw (M.pay M.lineCost p) n).fixed (M.pay P p)
  rw [mul_one] at h
  refine ⟨_,h,fun z=>ae_of_all _ fun y=>?_⟩
  rw [show M.pay P p=ENNReal.ofReal (v.mass+w.mass) from M.pay_const p]
  exact Profile.shifted v w (a.e (p,x,z)) (b.e (p,x,z))

end Model

end UV.OpticalMoment

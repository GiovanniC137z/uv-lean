import UV.OpticalEndpointSpinGreen
import UV.OpticalEndpointMask

/-! Every physical matrix entry of the dressed inverse is available at arbitrary shifted momentum. The two time arguments can independently be slab endpoints, integrated times or the live time of a split Fourier end. -/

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

open UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
variable {Ω : Type} [MeasurableSpace Ω] {p : Ω→M.Path}

def Mask.add {cal : Bool} {M : Model cal} {p : Ω→M.Path} (f g : M.Mask p) : M.Mask p where
  value u:=f.value u+g.value u
  m:=f.m.add g.m
  order:=(Power.const 2 (by norm_num)).times (f.order.cover g.order)
  local_bound u h:=by
    rw [pay_times,pay_const,ENNReal.ofReal_ofNat,two_mul]
    have k:=M.pay_cover f.order g.order (p u)
    exact (enorm_add_le _ _).trans (add_le_add ((f.local_bound u h).trans k.1)
      ((g.local_bound u h).trans k.2))

def frameEntry (p : Ω→M.Path) {k : Ω→Site} (hk : Measurable k)
    (i j : Bool) (a b : Slot) : M.Mask p :=
  Mask.fixed p (fun u=>tile (M.charged (k u)) i j a b)
    ((measurable_of_countable (fun k=>tile (M.charged k) i j a b)).comp hk) zero_le_one
    (fun _=>(spin_bound _ _ _).trans (tile_unit _ _ _))

def spinG (p : M.Path) (φ : ℝ→ℂ) (k : Site) :=
  Clifford.lift (M.charged k) (M.G p φ k)

theorem spin_price (φ : Ω→ℝ→ℂ) (k : Ω→Site) (a b : Slot) (t s : Ω→ℝ)
    (hp : Measurable p) (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (m : Measurable (Function.uncurry φ)) (c : ∀ u,Continuous (φ u)) (h : ∀ u t,‖φ u t‖=1) :
    ∃ H : M.Mask p,H.value=fun u=>M.spinG (p u) (φ u) (k u) (M.clip (t u)) (M.clip (s u)) a b := by
  choose W w using fun i j=>M.flight_price p φ k i j t s hp hk ht hs m c h
  let J:=fun i j=>(W i j).mul (M.frameEntry p hk i j a b)
  refine ⟨((J false false).add (J true false)).add ((J false true).add (J true true)),?_⟩
  funext u
  simp only [Mask.add,J,Mask.mul,w]
  rfl

theorem generator_exact (hb : M.E.b=1) (p : M.Path) (k : Site)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    Clifford.generator (M.charged k) M.m (M.field p (fun _=>-1) k t)=
      -((M.m:ℂ) • beta + alpha (M.zoomSymbol M.spinSeed (p.val t) (M.charged k))) := by
  rw [Clifford.generator,field,drive,optical_spin M hb (p.property t ht)]
  simp only [mul_neg_one,map_neg,Complex.conj_ofReal,neg_smul]
  have e : band false*U (M.charged k) + band true*U (M.charged k) = U (M.charged k) :=
    by rw [←add_mul,band_sum,one_mul]
  rw [add_assoc,←neg_add,←smul_add,e,←neg_add]

end Model

end UV.OpticalMoment

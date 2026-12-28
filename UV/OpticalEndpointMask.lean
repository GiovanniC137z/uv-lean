import UV.OpticalEndpointJoint
import UV.OpticalEndpointFaces

/-! Local factors left after the independent photon and hop weights have been extracted. Time ordering, spin contractions, phases and any finite number of dressed columns can be multiplied before Fourier transformation. -/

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

abbrev Base (X : Type) (n : ℕ) := M.Path × X × Modes4 n
abbrev Point (X Y : Type) (n : ℕ) := M.Base X n × Y × Site

variable {Ω : Type} [MeasurableSpace Ω] (p : Ω→M.Path)

structure Mask where
  value : Ω→ℂ
  m : Measurable value
  order : Power
  local_bound : ∀ u,M.inside (p u)→‖value u‖ₑ≤M.pay order (p u)

namespace Mask
variable {M p}

def fixed (p : Ω→M.Path) (f : Ω→ℂ) (m : Measurable f)
    {C : ℝ} (h : 0≤C) (b : ∀ u,‖f u‖≤C) : M.Mask p where
  value := f
  m := m
  order := Power.const C h
  local_bound u _ := by
    rw [pay_const,←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (b u)

def one {cal : Bool} (M : Model cal) (p : Ω→M.Path) : M.Mask p :=
  fixed p (fun _=>1) measurable_const zero_le_one (fun _=>norm_one.le)

def mul (f g : M.Mask p) : M.Mask p where
  value u := f.value u*g.value u
  m := f.m.mul g.m
  order := f.order.times g.order
  local_bound u h := by
    rw [enorm_mul,pay_times]
    exact mul_le_mul' (f.local_bound u h) (g.local_bound u h)

def restrict (f : M.Mask p) {A : Set Ω} (h : MeasurableSet A) : M.Mask p where
  value := A.indicator f.value
  m := f.m.indicator h
  order := f.order
  local_bound u a := by
    by_cases b : u∈A
    · rw [indicator_of_mem b]
      exact f.local_bound u a
    · rw [indicator_of_notMem b,enorm_zero]
      exact zero_le _

def pull {Y : Type} [MeasurableSpace Y] (f : M.Mask p) {g : Y→Ω} (h : Measurable g) :
    M.Mask (p ∘ g) where
  value := f.value ∘ g
  m := f.m.comp h
  order := f.order
  local_bound u := f.local_bound (g u)

end Mask

def clip (t : ℝ) := min M.T (max 0 t)
theorem clip_in (t : ℝ) : M.clip t∈Icc (0:ℝ) M.T :=
  ⟨le_min M.ht.le (le_max_left _ _),min_le_left _ _⟩
theorem clip_self {t : ℝ} (h : t∈Icc (0:ℝ) M.T) : M.clip t=t := by
  rw [clip,max_eq_right h.1,min_eq_right h.2]
theorem clip_m : Measurable M.clip := (continuous_const.min (continuous_const.max continuous_id)).measurable

def flight (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ) (u : Ω) :=
  M.G (p u) (φ u) (k u) i j (M.clip (t u)) (M.clip (s u))

theorem flight_price (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ)
    (hp : Measurable p) (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (m : Measurable (Function.uncurry φ)) (c : ∀ u,Continuous (φ u)) (h : ∀ u t,‖φ u t‖=1) :
    ∃ H : M.Mask p,H.value=M.flight p φ k i j t s := by
  obtain ⟨C,hC,b⟩:=M.dressed_bound
  refine ⟨⟨M.flight p φ k i j t s,
    M.G_m hp hk m c i j (M.clip_m.comp ht) (M.clip_m.comp hs),Power.linear C hC.le,?_⟩,rfl⟩
  intro u a
  rw [pay_linear,←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (b _ a _ (c u) (h u) (k u) i j _ (M.clip_in _) _ (M.clip_in _))

end Model

end UV.OpticalMoment

import UV.OpticalEndpointHopOnsite
import UV.OpticalEndpointHopMeasure

/-! A term of the actual two-slot onsite Neumann expansion, with one time per unmarked flip. The target slot is kept, so the empty string and the parity constraint are both present. -/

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

def rawString (w:ℝ→ℂ) (j:Bool) (s:ℝ) : (n:ℕ)→(Fin n→ℝ)→Bool→ℝ→ℂ
  | 0,_,i,t=>if i=j then M.bareSlot i t s else 0
  | n+1,x,i,t=>M.bareSlot i t (x 0)*flipEntry i (w (x 0))*
      rawString w j s n (x ∘ Fin.succ) (!i) (x 0)

theorem empty_string (w:ℝ→ℂ) (i:Bool) (t s:ℝ) (x:Fin 0→ℝ) :
    M.rawString w i s 0 x i t=M.bareSlot i t s ∧ M.rawString w (!i) s 0 x i t=0 := by
  cases i <;> simp [rawString]

theorem string_decay {w:ℝ→ℂ} (b:∀ t,‖w t‖≤|M.g|) (j:Bool) (s:ℝ) (n:ℕ) (x:Fin n→ℝ)
    (i:Bool) (t:ℝ) :
    ‖M.rawString w j s n x i t‖≤M.bareDecay t (firstHop n t x)*M.costTimes n x := by
  induction n generalizing i t with
  | zero=>
    simp only [rawString,costTimes,firstHop,bareDecay,sub_self,abs_zero,mul_zero,exp_zero,mul_one]
    split
    · exact (M.bareSlot_le i t s).trans (M.bareDecay_range t s).2
    · simp
  | succ n ih=>
    rw [rawString,norm_mul,norm_mul,flip_price,firstHop,costTimes]
    refine (mul_le_mul (mul_le_mul (M.bareSlot_le i t (x 0)) (b _)
      (norm_nonneg _) (M.bareDecay_range _ _).1.le) (ih (x ∘ Fin.succ) (!i) (x 0))
      (norm_nonneg _) (mul_nonneg (M.bareDecay_range _ _).1.le (abs_nonneg _))).trans_eq ?_
    ring

theorem string_bound {w:ℝ→ℂ} (b:∀ t,‖w t‖≤|M.g|) (j:Bool) (s:ℝ) (n:ℕ) (x:Fin n→ℝ)
    (i:Bool) (t:ℝ) : ‖M.rawString w j s n x i t‖≤M.costTimes n x :=
  (M.string_decay b j s n x i t).trans (mul_le_of_le_one_left
    (M.costTimes_nn _ _) (M.bareDecay_range _ _).2)

variable {Ω:Type} [MeasurableSpace Ω]

theorem string_m {w:Ω→ℝ→ℂ} (b:Measurable (Function.uncurry w))
    {s:Ω→ℝ} (hs:Measurable s) (i j:Bool) {n:ℕ} {x:Ω→Fin n→ℝ} {t:Ω→ℝ}
    (hx:Measurable x) (ht:Measurable t) :
    Measurable (fun z=>M.rawString (w z) j (s z) n (x z) i (t z)) := by
  induction n generalizing i t with
  | zero=>
    simp only [rawString]
    by_cases h:i=j
    · simp only [if_pos h];exact M.bareSlot_m _ ht hs
    · simp only [if_neg h];exact measurable_const
  | succ n ih=>
    have h := (measurable_pi_apply (0:Fin (n+1))).comp hx
    have f : Measurable (fun z=>w z (x z 0)) := b.comp (measurable_id.prodMk h)
    have c : Measurable (fun z=>flipEntry i (w z (x z 0))) := by
      cases i
      · exact f
      · exact continuous_star.measurable.comp f
    have y : Measurable (fun z=>x z ∘ Fin.succ) :=
      measurable_pi_lambda _ fun k=>(measurable_pi_apply k.succ).comp hx
    exact ((M.bareSlot_m i ht h).mul c).mul (ih (!i) y h)

end Model

end UV.OpticalMoment

import UV.OpticalEndpointHopString

/-! Move just the scalar density into the auxiliary time measure. The identity remains valid at zero coupling and for an empty string. -/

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

def tapeCost (z:Tape) := M.costTimes z.1 (timesAt z.1 z.2)

theorem tape_nonneg (z:Tape) : 0≤M.tapeCost z := M.costTimes_nn _ _
theorem tape_m : Measurable M.tapeCost :=
  by_length (x:=id) measurable_id (f:=fun n x _=>M.costTimes n x) fun n=>
    (M.costTimes_m n).comp measurable_fst

def hops (w:ℝ→ℂ) (i j:Bool) (t s:ℝ) (z:Tape) :=
  M.rawString w j s z.1 (timesAt z.1 z.2) i t

def paidHops (w:ℝ→ℂ) (i j:Bool) (t s:ℝ) (z:Tape) :=
  M.hops w i j t s z / (M.tapeCost z:ℂ)

theorem paid_unit {w:ℝ→ℂ} (b:∀ t,‖w t‖≤|M.g|) (i j:Bool) (t s:ℝ) (z:Tape) :
    ‖M.paidHops w i j t s z‖≤1 := by
  rw [paidHops,norm_div,Complex.norm_real,Real.norm_of_nonneg (M.tape_nonneg z)]
  exact div_le_one_of_le₀ (M.string_bound b j s _ _ i t) (M.tape_nonneg z)

theorem paid_exact {w:ℝ→ℂ} (b:∀ t,‖w t‖≤|M.g|) (i j:Bool) (t s:ℝ) (z:Tape) :
    (M.tapeCost z:ℂ)*M.paidHops w i j t s z=M.hops w i j t s z := by
  rw [paidHops]
  by_cases h:M.tapeCost z=0
  · have d : ‖M.hops w i j t s z‖≤M.tapeCost z:=M.string_bound b _ _ _ _ _ _
    rw [h] at d
    simp [norm_le_zero_iff.mp d]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)

theorem paid_original {w:ℝ→ℂ} (b:∀ t,‖w t‖≤|M.g|) (i j:Bool) (t s:ℝ)
    (n:ℕ) (x:Fin n→ℝ) : (M.costTimes n x:ℂ)*M.paidHops w i j t s (encode n x)=
      M.rawString w j s n x i t := by
  have a:=M.paid_exact b i j t s (encode n x)
  change (M.costTimes n (timesAt n (encode n x).2):ℂ)*M.paidHops w i j t s (encode n x)=
    M.rawString w j s n (timesAt n (encode n x).2) i t at a
  rw [Hopping.recover] at a
  exact a

variable {Ω:Type} [MeasurableSpace Ω] {w:Ω→ℝ→ℂ} {t s:Ω→ℝ} {z:Ω→Tape}

theorem paid_m (b:Measurable (Function.uncurry w)) (i j:Bool) (ht:Measurable t)
    (hs:Measurable s) (hz:Measurable z) :
    Measurable (fun u=>M.paidHops (w u) i j (t u) (s u) (z u)) := by
  refine Measurable.div ?_ (Complex.measurable_ofReal.comp (M.tape_m.comp hz))
  refine by_length hz (f:=fun n x u=>M.rawString (w u) j (s u) n x i (t u)) ?_
  intro n
  exact M.string_m (w:=fun q:(Fin n→ℝ) × Ω=>w q.2)
    (b.comp (measurable_fst.snd.prodMk measurable_snd)) (hs.comp measurable_snd) i j
    measurable_fst (ht.comp measurable_snd)

end Model

end UV.OpticalMoment

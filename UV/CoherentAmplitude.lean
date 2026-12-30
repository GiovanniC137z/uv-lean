import UV.CoherentQuadratic
import UV.CoherentTransition

/-! Apply each multiplication and positive-time heat step before the next insertion. Only the final ground-state matrix element is squared. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open scoped ComplexConjugate

def ordered (w : ℝ) : {h : ℕ} → (Fin (h+1) → ℝ) → (Fin (h+1) → Space n) →
    (Space n → ℂ) → ℂ
  | 0,_,k,f => ∫ x,conj (state w 0 x)*(phase (k 0) x*f x)
  | _+1,t,k,f => ordered w (tail t) (tail k) (transfer w (gap t) (fun x => phase (k 0) x*f x))

def amplitude (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n) :=
  ordered w t k (state w 0)
def duration (t : Fin (h+1) → ℝ) := t (Fin.last h)-t 0

theorem merge_phase (w : ℝ) (k : Fin (h+1) → Space n) (p x : Space n) (c : ℂ) :
    phase (k 0) x * (c * state w p x) =
      phase ((k+Pi.single 0 p : Fin (h+1) → Space n) 0) x * (c*state w 0 x) := by
  rw [Pi.add_apply,Pi.single_eq_same,ground_phase w p,phase,phase,phase,inner_add_right,
    Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem ordered_rebase (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n)
    (p : Space n) (c : ℂ) :
    ordered w t k (fun x => c*state w p x) =
    ordered w t (k+Pi.single 0 p) (fun x => c*state w 0 x) := by
  cases h with
  | zero => simp_rw [ordered,merge_phase w k]
  | succ h =>
    have he : tail (k+Pi.single 0 p)=tail k := by ext; simp [tail]
    rw [ordered]
    conv_rhs => rw [ordered,he]
    simp_rw [merge_phase w k]

theorem duration_split (t : Fin (h+2) → ℝ) : duration t=gap t + duration (tail t) := by
  unfold duration gap tail
  rw [show (0:Fin (h+1)).succ=1 from rfl,show (Fin.last h).succ=Fin.last (h+1) from rfl]
  ring

theorem ordered_exact (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (k : Fin (h+1) → Space n) (c : ℂ) :
    ordered w t k (fun x => c*state w 0 x) =
    c * (exp (-energy w n * duration t - Q w t k/(4*w)):ℂ) := by
  have he {m : ℕ} (c : ℂ) (k : Fin (m+1) → Space n) (x : Space n) :
      phase (k 0) x * (c*state w 0 x) = c * state w (k 0) x := by
    rw [ground_phase w (k 0)]
    ring
  induction h generalizing c with
  | zero =>
    rw [ordered,q_single,show duration t=0 by simp [duration,Fin.last_zero]]
    simp_rw [he c k, mul_left_comm (conj _) c]
    rw [integral_const_mul,base_pair hw]
    simp [neg_div]
  | succ h ih =>
    rw [ordered]
    simp_rw [he c k]
    have hh : transfer w (gap t) (fun y => c*state w (k 0) y) =
        fun y => (c*(exp (exponent w (k 0) (gap t)):ℂ)) *
          state w (drift w (gap t) • k 0) y := by
      funext y
      rw [transfer_state hw (gap_pos ht).le,evolved,mul_assoc]
    rw [hh,ordered_rebase,ih (tail_inc ht),duration_split,mul_assoc,←Complex.ofReal_mul,
      ←exp_add,q_merge w ht]
    unfold exponent merge shift
    ring_nf

theorem amplitude_exact (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (k : Fin (h+1) → Space n) :
    amplitude w t k=(exp (-energy w n * duration t - Q w t k/(4*w)):ℂ) := by
  simpa [amplitude] using ordered_exact hw ht k 1

end UV.CoherentVisit

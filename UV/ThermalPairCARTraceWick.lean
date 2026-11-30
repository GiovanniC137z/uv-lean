import UV.ThermalPairCARTrace

/-! Thermal CAR Wick reduction in the genuine occupation Gibbs state.
Partners are chosen positionally in a finite operator word, with a sign
for every intervening odd operation. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real

def word (w : List Letter) : Op := (w.map operator).prod

@[simp] theorem word_nil : word []=1 := rfl

@[simp] theorem word_cons (a : Letter) (w : List Letter) : word (a::w)=operator a*word w := rfl

theorem word_append (u v : List Letter) : word (u++v)=word u*word v := by simp [word]

/-- Rotating the distinguished operator from the far right back to the
left changes its Boltzmann factor according to its charge direction. -/
def rotation (β d m : ℝ) (a : Letter) : ℂ :=
  if a.1 then (exp (-β*energy d m a.2):ℂ)⁻¹ else (exp (-β*energy d m a.2):ℂ)

private theorem rotate (β d m : ℝ) (a : Letter) (Y : Op) :
    gibbs β d m (Y*operator a)=rotation β d m a*gibbs β d m (operator a*Y) := by
  rcases a with ⟨b,i⟩
  cases b
  · exact (gibbs_cycle β d m i Y).1
  · change gibbs β d m (Y*mode true i)=_⁻¹*gibbs β d m (mode true i*Y)
    rw [(gibbs_cycle β d m i Y).2,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]

/-- Sum over all possible partners in the tail. The prefix consists of
operators skipped while seeking a partner and retains its ordering.
Only words shorter by two operations enter the evaluation function. -/
def partnerSum (f : List Letter→ℂ) (a : Letter) (pre : List Letter) : List Letter→ℂ
  | [] => 0
  | b::w => delta a b*f (pre++w)-partnerSum f a (pre++[b]) w

private theorem slide {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (a : Letter) (pre w : List Letter) :
    gibbs β d m (word pre*operator a*word w) =
      partnerSum (fun l => gibbs β d m (word l)) a pre w+
      (-1:ℂ)^w.length*gibbs β d m (word pre*word w*operator a) := by
  induction w generalizing pre with
  | nil => simp [partnerSum]
  | cons b w ih =>
    let tr := gibbs β d m
    let p := word pre
    let A := operator a
    let B := operator b
    let D := word w
    have row : p*A*(B*D)+p*B*(A*D)=delta a b • (p*D) := by
      calc _ = p*(A*B+B*A)*D := by noncomm_ring
           _ = _ := by rw [show A*B+B*A=delta a b • 1 from letter_car a b]; simp
    have rel : tr (p*A*(B*D))+tr (p*B*(A*D))=delta a b*tr (p*D) := by
      rw [←gibbs_add hβ hd hm,row,gibbs_smul]
    have step := ih (pre++[b])
    simp only [word_append,word_cons,word_nil,mul_one,mul_assoc] at step
    simp only [word_cons,partnerSum,List.length_cons,pow_succ,word_append]
    change tr (p*A*(B*D))=delta a b*tr (p*D)-_+_ * _*tr (p*(B*D)*A)
    change tr (p*(B*(A*D))) = _+_*tr (p*(B*(D*A))) at step
    rw [mul_assoc p B] at rel
    rw [step] at rel
    simp only [mul_assoc] at rel ⊢
    linear_combination rel

/-- Exact signed partner recurrence for both parities of the remaining
word, with all prefactors from the trace cyclicity of the physical modes. -/
theorem thermal_wick_step {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (a : Letter) (w : List Letter) :
    (1-(-1:ℂ)^w.length*rotation β d m a)*gibbs β d m (word (a::w))=
      partnerSum (fun l => gibbs β d m (word l)) a [] w := by
  have step := slide hβ hd hm a [] w
  simp only [word_nil,one_mul,rotate] at step
  rw [word_cons]
  linear_combination step

private theorem partner_congr (a : Letter) (pre w : List Letter) {f g : List Letter → ℂ}
    (same : ∀ l : List Letter, l.length+1≤pre.length+w.length → f l=g l) :
    partnerSum f a pre w=partnerSum g a pre w := by
  induction w generalizing pre with
  | nil => rfl
  | cons b w ih =>
    simp only [partnerSum]
    rw [same (pre++w) (by simp; omega),ih (pre++[b]) (fun l hl => same l (by
      simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢; omega))]

/-- Finite evaluation by recursive thermal contractions. The fuel is
bounded by the length of the original word. -/
def wickValue (β d m : ℝ) : ℕ→List Letter→ℂ
  | _,[] => 1
  | 0,_::_ => 0
  | n+1,a::w => partnerSum (wickValue β d m n) a [] w /
      (1-(-1:ℂ)^w.length*rotation β d m a)

private theorem denominator {β d m : ℝ} (hβ : 0<β) (hm : 0<m) (a : Letter) (n : ℕ) :
    1-(-1:ℂ)^n*rotation β d m a≠0 := by
  have he : 0<energy d m a.2 := sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg _))
  let q := exp (-β*energy d m a.2)
  have hq : 0<q := exp_pos _
  have hq1 : q<1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) he)
  have hqi : 1<q⁻¹ := (one_lt_inv₀ hq).mpr hq1
  have real (x : ℝ) (hx : 0<x) (hx1 : x≠1) : 1-(-1:ℂ)^n*(x:ℂ)≠0 := by
    rcases Nat.even_or_odd n with hn|hn
    · rw [hn.neg_one_pow,one_mul,sub_ne_zero]; exact_mod_cast hx1.symm
    · rw [hn.neg_one_pow,neg_one_mul,sub_neg_eq_add]
      exact_mod_cast (add_pos zero_lt_one hx).ne'
  cases h : a.1
  · simpa only [rotation,h,Bool.false_eq_true,ite_false,q] using real q hq hq1.ne
  · simpa only [rotation,h,ite_true,←Complex.ofReal_inv] using real (q⁻¹) (inv_pos.mpr hq) hqi.ne'

/-- The full Gibbs trace of every finite word of actual torus occupation
modes equals its signed recursive contraction value. No finite Fock or
finite-volume momentum cutoff is imposed. -/
theorem thermal_word_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (n : ℕ) (w : List Letter) (bound : w.length ≤ n) :
    gibbs β d m (word w)=wickValue β d m n w := by
  induction n generalizing w with
  | zero =>
    have : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact gibbs_one hβ hd hm
  | succ n ih =>
    cases w with
    | nil => exact gibbs_one hβ hd hm
    | cons a w =>
      rw [wickValue]
      apply (eq_div_iff (denominator hβ hm a w.length)).mpr
      rw [mul_comm,thermal_wick_step hβ hd hm]
      apply partner_congr
      intro l hl
      apply ih
      simp only [List.length_cons,List.length_nil,zero_add] at bound hl
      omega

end UV.ThermalPair.CARTrace

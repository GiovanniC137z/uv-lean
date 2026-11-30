import UV.ThermalPairPhotonGibbs

/-! Thermal Wick reduction for the physical transverse modes on the full
joint occupation space. Commutation of the same sharp rows appearing in the
magnetic interaction supplies the Kronecker pairing. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared

/-- The Boltzmann multiplier for rotating a photon insertion from the
left end of the word to the right end in the Gibbs average. -/
def rotation (β d : ℝ) (a : Letter) : ℂ :=
  if a.1 then (exp (-β*photonFrequency d a.2):ℂ)⁻¹ else (exp (-β*photonFrequency d a.2):ℂ)

private theorem rotate {d : ℝ} (hd : 0<d) (β m : ℝ) (a : Letter) (X : Op) :
    gibbs β d m (X*ladder hd a)=rotation β d a*gibbs β d m (ladder hd a*X) := by
  rcases a with ⟨b,j⟩
  cases b
  · exact (gibbs_cycle hd β m j X).1
  · change gibbs β d m (X*creator hd j)=_⁻¹*gibbs β d m (creator hd j*X)
    rw [(gibbs_cycle hd β m j X).2,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]

def partnerSum (f : List Letter→ℂ) (a : Letter) (pre : List Letter) : List Letter→ℂ
  | [] => 0
  | b::w => delta a b*f (pre++w)+partnerSum f a (pre++[b]) w

private theorem word_diag {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (w : List Letter) : Summable (diagonal β d m (word hd w)) :=
  (word_summable_norm hβ hd hm w).of_norm

private theorem slide {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (a : Letter) (pre w : List Letter) :
    gibbs β d m (word hd pre*ladder hd a*word hd w) =
      partnerSum (fun l => gibbs β d m (word hd l)) a pre w+
      gibbs β d m (word hd pre*word hd w*ladder hd a) := by
  induction w generalizing pre with
  | nil => simp [partnerSum]
  | cons b w ih =>
    let tr := gibbs β d m
    let p := word hd pre
    let A := ladder hd a
    let B := ladder hd b
    let D := word hd w
    have row : p*A*(B*D)-p*B*(A*D)=delta a b • (p*D) := by
      calc
        _ = p*(A*B-B*A)*D := by simp only [mul_sub,sub_mul,mul_assoc]
        _ = _ := by rw [show A*B-B*A=delta a b • 1 from ladder_ccr hd a b]; simp
    have s₁ : Summable (diagonal β d m (p*A*(B*D))) := by
      simpa only [word_append,word_cons,mul_assoc,p,A,B,D] using word_diag hβ hd hm (pre++a::b::w)
    have s₂ : Summable (diagonal β d m (p*B*(A*D))) := by
      simpa only [word_append,word_cons,mul_assoc,p,A,B,D] using word_diag hβ hd hm (pre++b::a::w)
    have rel : tr (p*A*(B*D))-tr (p*B*(A*D))=delta a b*tr (p*D) := by
      rw [←gibbs_sub s₁ s₂,row,gibbs_smul]
    have step := ih (pre++[b])
    simp only [word_append,word_cons,word_nil,mul_one,mul_assoc] at step
    change tr (p*(B*(A*D))) = _+tr (p*(B*(D*A))) at step
    simp only [word_cons,partnerSum,word_append]
    change tr (p*A*(B*D))=delta a b*tr (p*D)+_+tr (p*(B*D)*A)
    rw [mul_assoc p B,step] at rel
    simp only [mul_assoc] at rel ⊢
    linear_combination rel

theorem thermal_wick_step {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (a : Letter) (w : List Letter) :
    (1-rotation β d a)*gibbs β d m (word hd (a::w))=
      partnerSum (fun l => gibbs β d m (word hd l)) a [] w := by
  have step := slide hβ hd hm a [] w
  simp only [word_nil,one_mul,rotate hd] at step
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

theorem rotation_denominator {β d : ℝ} (hβ : 0<β) (hd : 0<d) (a : Letter) :
    1-rotation β d a≠0 := by
  let q := exp (-β*photonFrequency d a.2)
  have hq : 0<q := exp_pos _
  have hq1 : q<1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (photonFrequency_pos hd a.2))
  have hqi : 1<q⁻¹ := (one_lt_inv₀ hq).mpr hq1
  cases h : a.1
  · rw [rotation,h,if_neg Bool.false_ne_true,sub_ne_zero]
    exact_mod_cast hq1.ne'
  · rw [rotation,h,if_pos rfl,←Complex.ofReal_inv,sub_ne_zero]
    exact_mod_cast hqi.ne

def wickValue (β d : ℝ) : ℕ→List Letter→ℂ
  | _,[] => 1
  | 0,_::_ => 0
  | n+1,a::w => partnerSum (wickValue β d n) a [] w /(1-rotation β d a)

/-- Every finite ordered word of the sharp transverse photon rows has
the exact Bose Wick value on the full Gibbs system. -/
theorem thermal_word_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (n : ℕ) (w : List Letter) (bound : w.length≤n) :
    gibbs β d m (word hd w)=wickValue β d n w := by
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
      apply (eq_div_iff (rotation_denominator hβ hd a)).mpr
      rw [mul_comm,thermal_wick_step hβ hd hm]
      apply partner_congr
      intro l hl
      apply ih
      simp only [List.length_cons,List.length_nil,zero_add] at bound hl
      omega

theorem thermal_two_point {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (a b : Letter) :
    gibbs β d m (ladder hd a*ladder hd b)=delta a b/(1-rotation β d a) := by
  simpa only [word_cons,word_nil,mul_one,wickValue,partnerSum,List.nil_append,add_zero] using
    thermal_word_wick hβ hd hm 2 [a,b] (by simp)

theorem thermal_two_point_orders {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i j : MaxwellMode) :
    let q : ℂ := exp (-β*photonFrequency d i)
    let δ : ℂ := if i=j then 1 else 0
    gibbs β d m (annihilator hd i*creator hd j)=δ/(1-q) ∧
    gibbs β d m (creator hd j*annihilator hd i)=q*δ/(1-q) := by
  intro q δ
  have eq : gibbs β d m (annihilator hd i*creator hd j)=δ/(1-q) := by
    have e := thermal_two_point hβ hd hm (false,i) (true,j)
    by_cases h : i=j <;> simpa [ladder,rotation,q,δ,delta,h] using e
  exact ⟨eq,by rw [(gibbs_cycle hd β m i (creator hd j)).1,eq]; ring⟩

end UV.ThermalPair.PhotonTrace

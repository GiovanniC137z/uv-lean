import UV.ThermalPairCARTraceWick

/-! Euclidean time ordering of arbitrary finite free CAR words on the
physical Fock space. Nonnegative heat intervals sum around one thermal
circle, and each operator acquires exactly its signed energy factor. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real Smeared Occupation
open scoped NNReal

private local instance : LinearOrder PairFermionMode :=
  let e := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' e.choose e.choose_spec

def heatPhase (d m : ℝ) (a : Letter) (s : ℝ) : ℂ :=
  exp ((if a.1 then s else -s)*energy d m a.2)

theorem commute_heat (d m : ℝ) (a : Letter) {s : ℝ} (hs : 0≤s) :
    operator a*freeHeat hs d m = heatPhase d m a s • (freeHeat hs d m*operator a) := by
  rcases a with ⟨b,i⟩
  apply ContinuousLinearMap.ext; intro v
  apply lp.ext; funext z
  simp only [operator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    mode_apply,freeHeat_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have changeEnergy (x : ℝ) (h : physicalFreeEnergy d m (flip i z)=physicalFreeEnergy d m z+x) :
      (boltzmann s d m (flip i z):ℂ)= (exp (-s*x):ℂ)*(boltzmann s d m z:ℂ) := by
    rw [←Complex.ofReal_mul]
    congr 1
    unfold boltzmann; rw [h,←exp_add]; congr 1; ring
  by_cases hz : i∈z.1
  · have hn : i∉(flip i z).1 := by change ¬ i∈toggle i z.1; simp [hz]
    have drop := flip_energy_empty d m i (flip i z) hn
    rw [flip_flip] at drop
    rw [changeEnergy (-energy d m i) (by linarith only [drop])]
    cases b <;> simp [row,hz,heatPhase]
    ring
  · rw [changeEnergy (energy d m i) (flip_energy_empty d m i z hz)]
    cases b <;> simp [row,hz,heatPhase]
    ring

theorem heat_add {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (d m : ℝ) :
    freeHeat hs d m * freeHeat ht d m = freeHeat (add_nonneg hs ht) d m := by
  apply ContinuousLinearMap.ext; intro v
  apply lp.ext; funext z
  simp only [ContinuousLinearMap.mul_apply,freeHeat_apply,←mul_assoc,←Complex.ofReal_mul]
  congr 2
  unfold boltzmann
  rw [←exp_add]; congr 1; ring

/-- Each letter is followed by the nonnegative duration before the next
one (or the end of the circle). -/
abbrev Timed := Letter × ℝ≥0

def duration (w : List Timed) : ℝ≥0 := (w.map Prod.snd).sum

def operatorWord (d m : ℝ) (w : List Timed) : Op :=
  (w.map (fun a => operator a.1*freeHeat a.2.property d m)).prod

def phases (d m : ℝ) : List Timed → ℂ
  | [] => 1
  | a::w => heatPhase d m a.1 (duration (a::w))*phases d m w

private theorem word_factor (d m : ℝ) (w : List Timed) :
    operatorWord d m w= phases d m w •
      (freeHeat (duration w).property d m*word (w.map Prod.fst)) := by
  induction w with
  | nil =>
    simp only [operatorWord,List.map_nil,List.prod_nil,phases,one_smul,word_nil,mul_one]
    apply ContinuousLinearMap.ext; intro v
    apply lp.ext; funext z
    change v z=(boltzmann 0 d m z:ℂ)*v z
    simp [boltzmann]
  | cons a w ih =>
    let s := a.2
    let v := duration w
    change (operator a.1*freeHeat s.property d m)*operatorWord d m w=
      (heatPhase d m a.1 (duration (a::w))*phases d m w) •
        (freeHeat (duration (a::w)).property d m*(operator a.1*word (w.map Prod.fst)))
    rw [ih,Algebra.mul_smul_comm]
    change phases d m w • ((operator a.1*freeHeat s.property d m)*(freeHeat v.property d m*_))=_
    rw [←mul_assoc (operator a.1*_) (freeHeat v.property d m),mul_assoc (operator a.1),heat_add,
      commute_heat,Algebra.smul_mul_assoc,smul_smul,mul_assoc]
    rw [mul_comm (phases d m w)]; rfl

/-- Arbitrary ordered-time Gibbs traces are the scalar time factors times
the finite positional Wick value. The initial heat interval completes the
circle, so the total heat time in the denominator is the same β. -/
theorem ordered_word_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (w : List Timed) (time : (duration w:ℝ)≤β) :
    (∑' z : JointOccupation, ((freeHeat (sub_nonneg.mpr time) d m*operatorWord d m w) (ket z)) z)/
      (partition β d m:ℂ) =
      phases d m w*wickValue β d m w.length (w.map Prod.fst) := by
  rw [word_factor,Algebra.mul_smul_comm,←mul_assoc,heat_add]
  have total : β-(duration w:ℝ)+(duration w:ℝ)=β := by ring
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,freeHeat_apply,tsum_mul_left,mul_div_assoc]
  apply congrArg (phases d m w*·)
  change (∑' z : JointOccupation, (boltzmann (β-(duration w:ℝ)+(duration w:ℝ)) d m z:ℂ)*(word (w.map Prod.fst) (ket z)) z)/(partition β d m:ℂ)=_
  rw [total]
  exact thermal_word_wick hβ hd hm w.length _ (by simp)

end UV.ThermalPair.CARTrace

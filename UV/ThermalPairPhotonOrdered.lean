import UV.ThermalPairPhotonWick

/-! Pulling the free heat intervals through the sharp photon insertions
preserves the actual occupation coordinates. The resulting positional
Wick reduction gives their ordered Euclidean Gibbs traces. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared Smeared.Interaction
open scoped NNReal

/-- The restriction of the existing physical free heat operator to its
invariant occupation core. -/
def freeHeat {s : ℝ} (hs : 0≤s) (d m : ℝ) : Op :=
  (CARTrace.freeHeat hs d m).toLinearMap.restrict (p := finiteCore) (q := finiteCore) (by
    rintro v ⟨S,hS⟩
    refine ⟨S,fun z hz => ?_⟩
    change CARTrace.freeHeat hs d m v z=0
    rw [CARTrace.freeHeat_apply,hS z hz,mul_zero])

@[simp] theorem freeHeat_apply {s : ℝ} (hs : 0≤s) (d m : ℝ) (v : Core)
    (z : JointOccupation) :
    (freeHeat hs d m v).val z=(CARTrace.boltzmann s d m z:ℂ)*v.val z := rfl

def heatPhase (d : ℝ) (a : Letter) (s : ℝ) : ℂ :=
  exp ((if a.1 then s else -s)*photonFrequency d a.2)

theorem commute_heat {d : ℝ} (hd : 0<d) (m : ℝ) (a : Letter) {s : ℝ} (hs : 0≤s) :
    ladder hd a*freeHeat hs d m=heatPhase d a s • (freeHeat hs d m*ladder hd a) := by
  rcases a with ⟨b,j⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply lp.ext
  funext z
  simp only [Module.End.mul_apply,LinearMap.smul_apply,Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have shift (w : JointOccupation) (x : ℝ)
      (h : physicalFreeEnergy d m w=physicalFreeEnergy d m z+x) :
      (CARTrace.boltzmann s d m w:ℂ) = (exp (-s*x):ℂ)*(CARTrace.boltzmann s d m z:ℂ) := by
    rw [←Complex.ofReal_mul]
    congr 1
    unfold CARTrace.boltzmann
    rw [h,←exp_add]
    congr 1
    ring
  cases b
  · simp only [ladder,Bool.false_eq_true,if_false,annihilator_coord,freeHeat_apply,heatPhase]
    rw [shift _ _ (physicalFreeEnergy_raise d m j z)]
    ring
  · simp only [ladder,if_true,creator_coord,freeHeat_apply,heatPhase]
    by_cases h : z.2 j=0
    · simp [h]
    · have e := physicalFreeEnergy_raise d m j (lower j z)
      rw [raise_lower j z h] at e
      rw [shift _ (-(photonFrequency d j)) (by linarith only [e]),neg_mul_neg]
      ring

theorem heat_add {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (d m : ℝ) :
    freeHeat hs d m*freeHeat ht d m=freeHeat (add_nonneg hs ht) d m := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply lp.ext
  funext z
  simp only [Module.End.mul_apply,freeHeat_apply,←mul_assoc,←Complex.ofReal_mul]
  congr 2
  unfold CARTrace.boltzmann
  rw [←exp_add]
  congr 1
  ring

abbrev Timed := Letter × ℝ≥0

def duration (w : List Timed) : ℝ≥0 := (w.map Prod.snd).sum

def operatorWord {d : ℝ} (hd : 0<d) (m : ℝ) (w : List Timed) : Op :=
  (w.map (fun a => ladder hd a.1*freeHeat a.2.property d m)).prod

def phases (d : ℝ) : List Timed → ℂ
  | [] => 1
  | a::w => heatPhase d a.1 (duration (a::w))*phases d w

theorem word_factor {d : ℝ} (hd : 0<d) (m : ℝ) (w : List Timed) :
    operatorWord hd m w=phases d w •
      (freeHeat (duration w).property d m*word hd (w.map Prod.fst)) := by
  induction w with
  | nil =>
    simp only [operatorWord,List.map_nil,List.prod_nil,phases,one_smul,word_nil,mul_one]
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply lp.ext
    funext z
    change v.val z=(CARTrace.boltzmann 0 d m z:ℂ)*v.val z
    simp [CARTrace.boltzmann]
  | cons a w ih =>
    let s := a.2
    let v := duration w
    change (ladder hd a.1*freeHeat s.property d m)*operatorWord hd m w=
      (heatPhase d a.1 (duration (a::w))*phases d w) •
        (freeHeat (duration (a::w)).property d m*(ladder hd a.1*word hd (w.map Prod.fst)))
    rw [ih,Algebra.mul_smul_comm]
    change phases d w • ((ladder hd a.1*freeHeat s.property d m)*(freeHeat v.property d m*_))=_
    rw [←mul_assoc (ladder hd a.1*_) (freeHeat v.property d m),mul_assoc (ladder hd a.1),heat_add,
      commute_heat,Algebra.smul_mul_assoc,smul_smul,mul_assoc,mul_comm (phases d w)]
    rfl

/-- The initial heat interval completes the circle with the same
physical inverse temperature as the normalization of the trace. -/
def orderedDiagonal {β d : ℝ} (hd : 0<d) (m : ℝ) (w : List Timed)
    (h : (duration w:ℝ)≤β) (z : JointOccupation) : ℂ :=
  ((freeHeat (sub_nonneg.mpr h) d m*operatorWord hd m w) (ket z)).val z

theorem ordered_diagonal {β d : ℝ} (hd : 0<d) (m : ℝ) (w : List Timed)
    (h : (duration w:ℝ)≤β) (z : JointOccupation) :
    orderedDiagonal hd m w h z=phases d w*diagonal β d m (word hd (w.map Prod.fst)) z := by
  rw [orderedDiagonal,word_factor,Algebra.mul_smul_comm,←mul_assoc,heat_add]
  have total : β-(duration w:ℝ)+(duration w:ℝ)=β := by ring
  simp only [LinearMap.smul_apply,Module.End.mul_apply,Submodule.coe_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,freeHeat_apply,diagonal]
  change phases d w*((CARTrace.boltzmann (β-(duration w:ℝ)+(duration w:ℝ)) d m z:ℂ)*_)=_
  rw [total]

/-- The untruncated, time-ordered, multimode photon trace is absolutely
convergent and evaluates to the Bose Wick pairings with their exact
Euclidean time factors. -/
theorem ordered_word_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (w : List Timed) (h : (duration w:ℝ)≤β) :
    Summable (fun z => ‖orderedDiagonal hd m w h z‖) ∧
    (∑' z,orderedDiagonal hd m w h z)/(CARTrace.partition β d m:ℂ)=
      phases d w*wickValue β d w.length (w.map Prod.fst) := by
  simp only [ordered_diagonal hd m w h,norm_mul,tsum_mul_left,mul_div_assoc]
  refine ⟨(word_summable_norm hβ hd hm _).mul_left _,?_⟩
  change phases d w*gibbs β d m (word hd (w.map Prod.fst))=_
  rw [thermal_word_wick hβ hd hm w.length _ (by simp)]

end UV.ThermalPair.PhotonTrace

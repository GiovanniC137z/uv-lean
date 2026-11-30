import UV.ThermalPairInteractionLadders
import UV.ThermalPairFreeCommutators
import UV.ThermalPairCARTrace

/-! The joint finite-occupation core is invariant under every sharp
transverse photon ladder. Its coordinates agree with the rows used by
the realized magnetic interaction. -/

noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared Smeared.Interaction
open scoped ComplexInnerProductSpace

def finiteCore : Submodule ℂ MatterOccupation where
  carrier := {v | FiniteSupport v}
  zero_mem' := ⟨∅,by simp⟩
  add_mem' := by
    rintro x y ⟨S,hS⟩ ⟨T,hT⟩
    refine ⟨S∪T,fun z hz => ?_⟩
    rw [Finset.mem_union,not_or] at hz
    change x z+y z=0
    rw [hS z hz.1,hT z hz.2,add_zero]
  smul_mem' := by
    rintro c x ⟨S,hS⟩
    refine ⟨S,fun z hz => ?_⟩
    change c*x z=0
    rw [hS z hz,mul_zero]

abbrev Core := ↥finiteCore
abbrev Op := Module.End ℂ Core

def ket (z : JointOccupation) : Core :=
  ⟨CARTrace.ket z,{z},fun w h => lp.single_apply_ne _ _ _ (by simpa using h)⟩

theorem ket_coord (w z : JointOccupation) :
    (ket w : MatterOccupation) z = if z=w then 1 else 0 := by
  by_cases h : z=w
  · subst z
    simp [ket,CARTrace.ket]
  · rw [if_neg h]
    exact lp.single_apply_ne _ _ _ h

def photonDomain (d : ℝ) (v : Core) : domain d :=
  ⟨v.val,domain_of_support d v.property⟩

def annihilator {d : ℝ} (hd : 0<d) (j : MaxwellMode) : Op where
  toFun v := ⟨photonAnnihilationRow hd v.val (photonDomain d v).property j,
    annihilation_support hd (photonDomain d v) v.property j⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext z
    change (sqrt ((z.2 j:ℝ)+1):ℂ)*(x.val (raise j z)+y.val (raise j z))=_
    exact mul_add ..
  map_smul' c x := by
    apply Subtype.ext
    apply lp.ext
    funext z
    change (sqrt ((z.2 j:ℝ)+1):ℂ)*(c*x.val (raise j z))=c*((sqrt ((z.2 j:ℝ)+1):ℂ)*x.val (raise j z))
    exact mul_left_comm ..

def creator {d : ℝ} (hd : 0<d) (j : MaxwellMode) : Op where
  toFun v := ⟨creation hd v.val (photonDomain d v).property j,
    creation_support hd (photonDomain d v) v.property j⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext z
    change (sqrt (z.2 j:ℝ):ℂ)*(x.val (lower j z)+y.val (lower j z))=_
    exact mul_add ..
  map_smul' c x := by
    apply Subtype.ext
    apply lp.ext
    funext z
    change (sqrt (z.2 j:ℝ):ℂ)*(c*x.val (lower j z))=c*((sqrt (z.2 j:ℝ):ℂ)*x.val (lower j z))
    exact mul_left_comm ..

@[simp] theorem annihilator_coord {d : ℝ} (hd : 0<d) (j : MaxwellMode) (v : Core)
    (z : JointOccupation) :
    (annihilator hd j v : MatterOccupation) z =
      (sqrt ((z.2 j:ℝ)+1):ℂ)*v.val (raise j z) := rfl

@[simp] theorem creator_coord {d : ℝ} (hd : 0<d) (j : MaxwellMode) (v : Core)
    (z : JointOccupation) :
    (creator hd j v : MatterOccupation) z = (sqrt (z.2 j:ℝ):ℂ)*v.val (lower j z) := rfl

theorem ladder_adjoint {d : ℝ} (hd : 0<d) (j : MaxwellMode) (x y : Core) :
    ⟪creator hd j x,y⟫=⟪x,annihilator hd j y⟫ :=
  row_adjoint hd _ _ (photonDomain d x).property (photonDomain d y).property j

theorem annihilators_commute {d : ℝ} (hd : 0<d) (i j : MaxwellMode) :
    annihilator hd i*annihilator hd j = annihilator hd j*annihilator hd i := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ann_ann hd (photonDomain d x) x.property i j

theorem creators_commute {d : ℝ} (hd : 0<d) (i j : MaxwellMode) :
    creator hd i*creator hd j = creator hd j*creator hd i := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪creator hd i (creator hd j x),y⟫=⟪creator hd j (creator hd i x),y⟫
  rw [ladder_adjoint,ladder_adjoint,ladder_adjoint,ladder_adjoint]
  congr 1
  exact DFunLike.congr_fun (annihilators_commute hd j i) y

theorem annihilator_creator {d : ℝ} (hd : 0<d) (i j : MaxwellMode) :
    annihilator hd i*creator hd j=creator hd j*annihilator hd i+(if i=j then 1 else 0) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  by_cases h : i=j
  · subst j
    have e := ann_cre hd (photonDomain d x) x.property i i
    simpa only [LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,Submodule.coe_add] using e
  · have e := ann_cre hd (photonDomain d x) x.property i j
    simp only [if_neg h] at e
    simpa only [if_neg h,add_zero,Module.End.mul_apply] using e

theorem annihilator_ket_raise {d : ℝ} (hd : 0<d) (j : MaxwellMode) (z : JointOccupation) :
    annihilator hd j (ket (raise j z)) = (sqrt ((z.2 j:ℝ)+1):ℂ) • ket z := by
  apply Subtype.ext
  apply lp.ext
  funext w
  simp only [annihilator_coord,Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_coord]
  by_cases e : w=z
  · subst w; simp
  · rw [if_neg e,if_neg (fun he => e (raise_injective j he)),mul_zero,mul_zero]

theorem annihilator_ket_empty {d : ℝ} (hd : 0<d) (j : MaxwellMode) (z : JointOccupation)
    (hz : z.2 j=0) : annihilator hd j (ket z)=0 := by
  apply Subtype.ext
  apply lp.ext
  funext w
  have ne : raise j w≠z := by
    intro h
    have e := congrArg (fun u : JointOccupation => u.2 j) h
    simp only [raise,Finsupp.add_apply,Finsupp.single_eq_same,hz] at e
    omega
  simp [annihilator_coord,ket_coord,ne]

theorem creator_ket {d : ℝ} (hd : 0<d) (j : MaxwellMode) (z : JointOccupation) :
    creator hd j (ket z) = (sqrt ((z.2 j:ℝ)+1):ℂ) • ket (raise j z) := by
  apply Subtype.ext
  apply lp.ext
  funext w
  simp only [creator_coord,Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_coord]
  by_cases h : w=raise j z
  · subst w
    rw [lower_raise]
    simp [raise]
  · by_cases e : w.2 j=0
    · simp [e,h]
    · have ne : lower j w≠z := fun se => h (by rw [←se,raise_lower j w e])
      simp [h,ne]

abbrev Letter := Bool × MaxwellMode

def ladder {d : ℝ} (hd : 0<d) (a : Letter) : Op :=
  if a.1 then creator hd a.2 else annihilator hd a.2

def word {d : ℝ} (hd : 0<d) (w : List Letter) : Op := (w.map (ladder hd)).prod

@[simp] theorem word_nil {d : ℝ} (hd : 0<d) : word hd []=1 := rfl

@[simp] theorem word_cons {d : ℝ} (hd : 0<d) (a : Letter) (w : List Letter) :
    word hd (a::w)=ladder hd a*word hd w := rfl

theorem word_append {d : ℝ} (hd : 0<d) (l r : List Letter) :
    word hd (l++r)=word hd l*word hd r := by simp [word]

/-- The scalar commutator keeps the mode label and the order of the two
ladders. -/
def delta (a b : Letter) : ℂ :=
  if a.2=b.2 then (if a.1 then 0 else 1)-(if b.1 then 0 else 1) else 0

theorem ladder_ccr {d : ℝ} (hd : 0<d) (a b : Letter) :
    ladder hd a*ladder hd b-ladder hd b*ladder hd a=delta a b • 1 := by
  classical
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases a <;> cases b
  · rw [show ladder hd (false,i)*ladder hd (false,j)=
        ladder hd (false,j)*ladder hd (false,i) from annihilators_commute hd i j]
    simp [delta]
  · have e := annihilator_creator hd i j
    by_cases h : i=j
    · subst j
      change annihilator hd i*creator hd i-creator hd i*annihilator hd i=_
      rw [e]
      simp [delta]
    · change annihilator hd i*creator hd j-creator hd j*annihilator hd i=_
      rw [e]
      simp [delta,h]
  · have e := annihilator_creator hd j i
    by_cases h : i=j
    · subst j
      change creator hd i*annihilator hd i-annihilator hd i*creator hd i=_
      rw [e]
      simp [delta]
      change -(1:Op)=(-(1:ℂ)) • (1:Op)
      exact (neg_one_smul ℂ (1:Op)).symm
    · change creator hd i*annihilator hd j-annihilator hd j*creator hd i=_
      rw [e]
      simp [delta,h,Ne.symm h]
  · rw [show ladder hd (true,i)*ladder hd (true,j)=
        ladder hd (true,j)*ladder hd (true,i) from creators_commute hd i j]
    simp [delta]

end UV.ThermalPair.PhotonTrace

import UV.ThermalPairFreeEnergy
import UV.ThermalPairGraphLines

/-! Bounded CAR modes and the true free fermion/photon Gibbs trace. Both
time orderings are evaluated on the untruncated occupation Hilbert space. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real UV.SectorPlane Occupation Smeared
open scoped ComplexInnerProductSpace

private local instance : LinearOrder PairFermionMode :=
  let e := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' e.choose e.choose_spec

abbrev Op := MatterOccupation →L[ℂ] MatterOccupation

def energy (d m : ℝ) (i : PairFermionMode) := referenceEnergy d m (.inl i)

theorem torus_annihilator (i : PairFermionMode) : annihilator i = torusMode i.1 i.2 := rfl

def flip (i : PairFermionMode) : JointOccupation ≃ JointOccupation where
  toFun z := (toggle i z.1,z.2)
  invFun z := (toggle i z.1,z.2)
  left_inv := fun z => by simp
  right_inv := fun z => by simp

@[simp] theorem flip_flip (i : PairFermionMode) (z : JointOccupation) : flip i (flip i z)=z :=
  (flip i).left_inv z

def ket (z : JointOccupation) : MatterOccupation := lp.single 2 z 1

private theorem ket_apply (x y : JointOccupation) :
    ket x y=if x=y then 1 else 0 := by
  by_cases h : x=y
  · subst y; simp [ket]
  · rw [ket,lp.single_apply_ne _ _ _ (Ne.symm h),if_neg h]

/-- Coefficient of one CAR operation in an output occupation row. -/
def row (create : Bool) (i : PairFermionMode) (z : JointOccupation) : ℂ :=
  if create then (if i∈z.1 then sign i z.1 else 0)
  else (if i∈z.1 then 0 else sign i z.1)

def mode (create : Bool) (i : PairFermionMode) : Op := if create then creator i else annihilator i

theorem mode_apply (b : Bool) (i : PairFermionMode) (v : MatterOccupation) (z : JointOccupation) :
    mode b i v z=row b i z*v (flip i z) := by
  rcases z with ⟨S,γ⟩
  cases b <;> simp [mode,row,flip,annihilator_apply,creator_apply]

theorem mode_ket (b : Bool) (i : PairFermionMode) (z : JointOccupation) :
    mode b i (ket z)=row b i (flip i z) • ket (flip i z) := by
  apply lp.ext
  funext w
  rw [mode_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,ket_apply]
  by_cases e : flip i z=w
  · subst w; simp
  · have h : z≠flip i w := fun eq => e (by rw [eq,flip_flip])
    rw [if_neg e,if_neg h,mul_zero,mul_zero]

private theorem matter_sum (d m : ℝ) (z : JointOccupation) :
    matterEnergy d m z=∑ i∈z.1,energy d m i := by
  let a : PairFermionMode→₀ ℕ := Finsupp.indicator z.1 (fun _ _ => 1)
  have sup : a.support=z.1 := by ext i; simp [a,Finsupp.mem_support_iff]
  change (∑ i∈a.support,(a i:ℝ)*energy d m i)=_
  rw [sup]
  exact Finset.sum_congr rfl (fun i hi => by simp [a,Finsupp.indicator_apply,hi])

theorem flip_energy_empty (d m : ℝ) (i : PairFermionMode) (z : JointOccupation) (hz : i∉z.1) :
    physicalFreeEnergy d m (flip i z)=physicalFreeEnergy d m z+energy d m i := by
  simp only [physicalFreeEnergy,matter_sum]
  change (∑ j∈toggle i z.1,energy d m j)+photonEnergy d z=_
  rw [toggle,if_neg hz,@Finset.sum_insert _ _ _ _ _ (energy d m) LinearOrder.toDecidableEq hz]
  ring

def boltzmann (β d m : ℝ) (z : JointOccupation) := exp (-β*physicalFreeEnergy d m z)

def partition (β d m : ℝ) := ∑' z,boltzmann β d m z

theorem boltzmann_summable {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) :
    Summable (boltzmann β d m) := by
  have ref := freeOccupationEquiv.summable_iff.mpr (free_reference_gibbs hd hm hβ)
  exact ref.of_nonneg_of_le (fun _ => (exp_pos _).le) fun z =>
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (reference_le_physical d m z) (neg_nonpos.mpr hβ.le))

theorem partition_pos {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) : 0<partition β d m :=
  (boltzmann_summable hβ hd hm).tsum_pos (fun _ => (exp_pos _).le) (∅,0) (exp_pos _)

/-- Occupation-basis trace with its Gibbs normalization. -/
def gibbs (β d m : ℝ) (A : Op) : ℂ :=
  (∑' z, (boltzmann β d m z:ℂ)*(A (ket z)) z)/(partition β d m:ℂ)

private theorem diag_summable {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (A : Op) :
    Summable (fun z => (boltzmann β d m z:ℂ)*(A (ket z)) z) := by
  apply Summable.of_norm
  apply ((boltzmann_summable hβ hd hm).mul_right ‖A‖).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤boltzmann β d m z from (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have one : ‖ket z‖=1 := by simp [ket,lp.norm_single]
  exact (lp.norm_apply_le_norm (by norm_num) (A (ket z)) z).trans ((A.le_opNorm (ket z)).trans_eq (by rw [one,mul_one]))

theorem gibbs_add {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (A B : Op) :
    gibbs β d m (A+B)=gibbs β d m A+gibbs β d m B := by
  unfold gibbs
  simp only [ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply,mul_add,
    (diag_summable hβ hd hm A).tsum_add (diag_summable hβ hd hm B),add_div]

theorem gibbs_smul (β d m : ℝ) (a : ℂ) (A : Op) : gibbs β d m (a • A)=a*gibbs β d m A := by
  unfold gibbs
  simp only [ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,tsum_mul_left]
  ring

/-- Moving an annihilator or creator across the entire trace obtains its
exact occupation Boltzmann factor, for every bounded remaining operator. -/
theorem gibbs_cycle (β d m : ℝ) (i : PairFermionMode) (Y : Op) :
    let q : ℂ := exp (-β*energy d m i)
    gibbs β d m (Y*mode false i)=q*gibbs β d m (mode false i*Y) ∧
    gibbs β d m (mode true i*Y)=q*gibbs β d m (Y*mode true i) := by
  intro q
  have relation (z : JointOccupation) (hz : i∉z.1) :
      boltzmann β d m (flip i z)=exp (-β*energy d m i)*boltzmann β d m z := by
    unfold boltzmann
    rw [flip_energy_empty _ _ _ _ hz,←exp_add]; congr 1; ring
  have flip_mem (z : JointOccupation) : i∈(flip i z).1 ↔ i∉z.1 := mem_toggle_same i z.1
  constructor
  · unfold gibbs
    rw [←(flip i).tsum_eq (fun z => (boltzmann β d m z:ℂ)*((Y*mode false i) (ket z)) z)]
    rw [←mul_div_assoc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro z
    simp only [ContinuousLinearMap.mul_apply,mode_ket,flip_flip,map_smul,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,mode_apply]
    by_cases hz : i∈z.1
    · simp [row,hz]
    · rw [relation z hz]
      simp [row,hz,q]; ring
  · unfold gibbs
    rw [←(flip i).tsum_eq (fun z => (boltzmann β d m z:ℂ)*((mode true i*Y) (ket z)) z)]
    rw [←mul_div_assoc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro z
    simp only [ContinuousLinearMap.mul_apply,mode_ket,flip_flip,map_smul,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,mode_apply]
    by_cases hz : i∈z.1
    · simp [row,flip_mem,hz]
    · rw [relation z hz]
      simp [row,flip_mem,hz,q]; ring

@[simp] theorem gibbs_zero (β d m : ℝ) : gibbs β d m 0=0 := by simp [gibbs]

theorem gibbs_one {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) :
    gibbs β d m 1=1 := by
  have p := Complex.ofReal_ne_zero.mpr (partition_pos hβ hd hm).ne'
  unfold gibbs
  simp only [ContinuousLinearMap.one_apply,ket_apply,ite_true,mul_one,←Complex.ofReal_tsum]
  exact div_self p

/-- Kronecker covariance on the four physical spin/species slots and
the complete spatial lattice. The two orderings have the Fermi vacancy
and occupation weights, respectively. -/
theorem free_two_point {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (i j : PairFermionMode) :
    let q : ℂ := exp (-β*energy d m i)
    let δ : ℂ := if i=j then 1 else 0
    gibbs β d m (mode false i*mode true j)=δ/(1+q) ∧
    gibbs β d m (mode true j*mode false i)=q*δ/(1+q) := by
  intro q δ
  have car : mode true j*mode false i+mode false i*mode true j=(if j=i then (1:Op) else 0) := by
    have h := occupation_mixed (K := PairFermionMode) (Γ := MaxwellMode→₀ ℕ) j i
    by_cases e : j=i <;> simpa [mode,ContinuousLinearMap.star_eq_adjoint,occupation_adjoint,e] using h
  have sum := congrArg (gibbs β d m) car
  rw [gibbs_add hβ hd hm] at sum
  have val : gibbs β d m (if j=i then 1 else 0)=δ := by
    by_cases h : j=i
    · subst j; simp [δ,gibbs_one hβ hd hm]
    · simp [δ,h,Ne.symm h]
  rw [val,(gibbs_cycle β d m i (mode true j)).1] at sum
  have nz : (1+q)≠0 := by
    dsimp only [q]
    exact_mod_cast (add_pos (by norm_num : 0<(1:ℝ)) (exp_pos (-β*energy d m i))).ne'
  have f : gibbs β d m (mode false i*mode true j)=δ/(1+q) := by
    apply (eq_div_iff nz).mpr
    change q*_+_=δ at sum
    linear_combination sum
  exact ⟨f,by rw [(gibbs_cycle β d m i (mode true j)).1,f]; ring⟩

/-- The diagonal free heat operator on the full physical Fock space. -/
def freeHeat {s : ℝ} (hs : 0≤s) (d m : ℝ) : Op :=
  occupationDiagonal (fun z => (boltzmann s d m z:ℂ)) zero_le_one (fun z => by
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0≤boltzmann s d m z from (exp_pos _).le)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (physical_nonnegative d m z)))

@[simp] theorem freeHeat_apply {s : ℝ} (hs : 0≤s) (d m : ℝ) (v : MatterOccupation) (z : JointOccupation) :
    freeHeat hs d m v z=(boltzmann s d m z:ℂ)*v z := rfl

/-- The normalized trace of two bounded insertions between the free
heat operators of lengths β−τ and τ. -/
def splitTrace {β τ : ℝ} (hτ : 0≤τ) (ht : τ≤β) (d m : ℝ) (A B : Op) : ℂ :=
  (∑' z : JointOccupation, ((freeHeat (sub_nonneg.mpr ht) d m*A*freeHeat hτ d m*B) (ket z)) z)/
    (partition β d m:ℂ)

/-- Pull a single time-dependent CAR insertion through the free heat
operator directly on each underlying occupation. -/
theorem split_mode {β τ : ℝ} (hτ : 0≤τ) (ht : τ≤β) (d m : ℝ) (b : Bool)
    (i : PairFermionMode) (B : Op) :
    splitTrace hτ ht d m (mode b i) B=
      (exp ((if b then τ else -τ)*energy d m i):ℂ)*gibbs β d m (mode b i*B) := by
  unfold splitTrace gibbs
  rw [←mul_div_assoc,←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro z
  simp only [ContinuousLinearMap.mul_apply,freeHeat_apply,mode_apply]
  have eq (w : JointOccupation) (x : ℝ)
      (h : physicalFreeEnergy d m (flip i w)=physicalFreeEnergy d m w+x) :
      boltzmann (β-τ) d m w*boltzmann τ d m (flip i w)=exp (-τ*x)*boltzmann β d m w := by
    unfold boltzmann
    rw [h,←exp_add,←exp_add]; congr 1; ring
  by_cases hz : i∈z.1
  · have hn : i∉(flip i z).1 := by simpa only [flip,Equiv.coe_fn_mk,mem_toggle_same,not_not] using hz
    have drop := flip_energy_empty d m i (flip i z) hn
    rw [flip_flip] at drop
    have val := eq z (-(energy d m i)) (by linarith only [drop])
    cases b
    · simp [row,hz]
    · simp only [row,if_pos hz,ite_true,neg_mul_neg] at val ⊢
      have h := congrArg Complex.ofReal val
      simp only [Complex.ofReal_mul] at h
      linear_combination (sign i z.1*((B (ket z)) (flip i z)))*h
  · have val := eq z (energy d m i) (flip_energy_empty d m i z hz)
    cases b
    · simp only [row,if_neg hz,Bool.false_eq_true,ite_false] at val ⊢
      have h := congrArg Complex.ofReal val
      simp only [Complex.ofReal_mul] at h
      linear_combination (sign i z.1*((B (ket z)) (flip i z)))*h
    · simp [row,hz]

/-- The vacancy propagates forward and the occupation propagates
backwards. A signed time ordering exchanges the two odd operators with
a minus sign when the creation insertion occurs first. -/
theorem ordered_rows {β d m τ : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hτ : 0≤τ) (ht : τ≤β) (i j : PairFermionMode) :
    let E := energy d m i
    let δ : ℂ := if i=j then 1 else 0
    splitTrace hτ ht d m (mode false i) (mode true j)=
      δ*(exp (-τ*E):ℂ)/(1+(exp (-β*E):ℂ)) ∧
    -splitTrace hτ ht d m (mode true i) (mode false j)=
      -(δ*(exp (-(β-τ)*E):ℂ)/(1+(exp (-β*E):ℂ))) := by
  intro E δ
  obtain ⟨f,_⟩ := free_two_point hβ hd hm i j
  constructor
  · rw [split_mode,f]; simp only [δ,E,Bool.false_eq_true,ite_false]; ring
  · by_cases e : j=i
    · subst j
      rw [split_mode,(free_two_point hβ hd hm i i).2]
      simp only [δ,if_pos rfl,ite_true,one_mul,mul_one]
      have hel : exp (-(β-τ)*E)=exp (τ*E)*exp (-β*E) := by rw [←exp_add]; congr 1; ring
      rw [hel,Complex.ofReal_mul]; dsimp only [E]; ring
    · rw [split_mode,(free_two_point hβ hd hm j i).2]
      simp [δ,e,Ne.symm e]

/-- One unsmeared matter insertion, including its creation bit and its
joint species, spin and momentum label. -/
abbrev Letter := Bool × PairFermionMode

def operator (a : Letter) : Op := mode a.1 a.2

def delta (a b : Letter) : ℂ := if a.1 ≠ b.1 ∧ a.2=b.2 then 1 else 0

/-- All four CAR anticommutators for the same bounded occupation modes. -/
theorem letter_car (a b : Letter) :
    operator a*operator b+operator b*operator a=delta a b • (1:Op) := by
  rcases a with ⟨a,i⟩; rcases b with ⟨b,j⟩
  have mixed (i j : PairFermionMode) := occupation_mixed (K := PairFermionMode) (Γ := MaxwellMode→₀ ℕ) i j
  have pure (i j : PairFermionMode) := occupation_anticommutes (Γ := MaxwellMode→₀ ℕ) i j
  cases a <;> cases b
  · simpa [operator,mode,delta] using pure i j
  · by_cases h : j=i <;> simpa [operator,mode,delta,ContinuousLinearMap.star_eq_adjoint,
      occupation_adjoint,h,Ne.symm,add_comm] using mixed j i
  · by_cases h : i=j <;> simpa [operator,mode,delta,ContinuousLinearMap.star_eq_adjoint,
      occupation_adjoint,h] using mixed i j
  · have eq := congrArg star (pure j i)
    simp only [star_add,star_mul,star_zero] at eq
    have sym : creator (Γ:=MaxwellMode→₀ ℕ) i*creator j+creator j*creator i=0 := by
      simpa only [ContinuousLinearMap.star_eq_adjoint,occupation_adjoint] using eq
    simpa [operator,mode,delta] using sym

end UV.ThermalPair.CARTrace

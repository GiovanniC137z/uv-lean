import UV.ThermalPairPhotonCore

/-! Absolute convergence and cyclicity of the physical occupation-basis
Gibbs trace for words in the transverse photon operators. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared Smeared.Interaction

theorem occupation_le_energy {d : ℝ} (hd : 0<d) (m : ℝ) (j : MaxwellMode)
    (z : JointOccupation) : (z.2 j:ℝ)≤physicalFreeEnergy d m z/photonFrequency d j := by
  apply (le_div_iff₀ (photonFrequency_pos hd j)).mpr
  rw [mul_comm]
  apply le_trans _ (photon_le_physical d m z)
  by_cases h : j∈z.2.support
  · exact Finset.single_le_sum (f := fun i => photonFrequency d i*(z.2 i:ℝ))
      (fun i _ => mul_nonneg (photonFrequency_pos hd i).le (Nat.cast_nonneg _)) h
  · rw [Finsupp.notMem_support_iff.mp h,Nat.cast_zero,mul_zero]
    exact photonEnergy_nonnegative d z

private theorem sqrt_le_energy {d : ℝ} (hd : 0<d) (m : ℝ) (j : MaxwellMode)
    (z : JointOccupation) : sqrt ((z.2 j:ℝ)+1)≤
      (1+(photonFrequency d j)⁻¹)*(1+physicalFreeEnergy d m z) := by
  have h := occupation_le_energy hd m j z
  rw [div_eq_mul_inv,mul_comm] at h
  have he := physical_nonnegative d m z
  have hk := inv_nonneg.mpr (photonFrequency_pos hd j).le
  have hs : sqrt ((z.2 j:ℝ)+1)≤(z.2 j:ℝ)+1 := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [sq_nonneg (z.2 j:ℝ),Nat.cast_nonneg (α := ℝ) (z.2 j)]
  exact hs.trans (by nlinarith [mul_nonneg hk he])

private theorem raised_energy_budget {d : ℝ} (hd : 0<d) (m : ℝ) (j : MaxwellMode)
    (z : JointOccupation) :
    1+physicalFreeEnergy d m (raise j z)≤(1+photonFrequency d j)*(1+physicalFreeEnergy d m z) := by
  rw [physicalFreeEnergy_raise]
  nlinarith only [mul_nonneg (photonFrequency_pos hd j).le (physical_nonnegative d m z)]

private theorem lowered_energy_budget {d : ℝ} (hd : 0<d) (m : ℝ) (j : MaxwellMode)
    (z : JointOccupation) (h : z.2 j≠0) :
    1+physicalFreeEnergy d m (lower j z)≤(1+photonFrequency d j)*(1+physicalFreeEnergy d m z) := by
  have hr := physicalFreeEnergy_raise d m j (lower j z)
  rw [raise_lower j z h] at hr
  nlinarith only [hr,(photonFrequency_pos hd j).le,
    mul_nonneg (photonFrequency_pos hd j).le (physical_nonnegative d m z)]

def wordBudget (d : ℝ) : List Letter → ℝ
  | [] => 1
  | a::w => (1+(photonFrequency d a.2)⁻¹)*(1+photonFrequency d a.2)^w.length*wordBudget d w

private theorem wordBudget_nonneg {d : ℝ} (hd : 0<d) (w : List Letter) : 0≤wordBudget d w := by
  induction w with
  | nil => simp [wordBudget]
  | cons a w ih =>
    have h := photonFrequency_pos hd a.2
    unfold wordBudget
    positivity

private theorem row_norm_le {d : ℝ} (hd : 0<d) (m : ℝ) (a : Letter) (v : Core)
    (z : JointOccupation) (C : ℝ) (n : ℕ) (hC : 0≤C)
    (hv : ∀ u : JointOccupation, ‖v.val u‖≤C*(1+physicalFreeEnergy d m u)^n) :
    ‖(ladder hd a v).val z‖≤
      ((1+(photonFrequency d a.2)⁻¹)*(1+photonFrequency d a.2)^n*C)*
        (1+physicalFreeEnergy d m z)^(n+1) := by
  rcases a with ⟨b,j⟩
  let k := photonFrequency d j
  let e := 1+physicalFreeEnergy d m z
  have hk : 0<k := photonFrequency_pos hd j
  have he : 0≤e := by dsimp [e]; linarith only [physical_nonnegative d m z]
  change ‖(ladder hd (b,j) v).val z‖≤((1+k⁻¹)*(1+k)^n*C)*e^(n+1)
  have bound (u : JointOccupation) (x : ℝ) (hx : 0≤x) (hx' : x≤(1+k⁻¹)*e)
      (hu : 1+physicalFreeEnergy d m u≤(1+k)*e) :
      ‖(x:ℂ)*v.val u‖≤((1+k⁻¹)*(1+k)^n*C)*e^(n+1) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]
    calc
      x*‖v.val u‖ ≤ ((1+k⁻¹)*e)*(C*((1+k)*e)^n) :=
        mul_le_mul hx' ((hv u).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [physical_nonnegative d m u]) hu n) hC))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ]; ring
  cases b
  · exact bound (raise j z) _ (sqrt_nonneg _) (sqrt_le_energy hd m j z) (raised_energy_budget hd m j z)
  · change ‖(sqrt (z.2 j:ℝ):ℂ)*v.val (lower j z)‖≤_
    by_cases hz : z.2 j=0
    · simp only [hz,Nat.cast_zero,sqrt_zero,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
    · apply bound (lower j z) _ (sqrt_nonneg _) _ (lowered_energy_budget hd m j z hz)
      exact (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans (sqrt_le_energy hd m j z)

theorem word_coord_bound {d : ℝ} (hd : 0<d) (m : ℝ) (w : List Letter) (v : Core)
    (hv : ∀ z : JointOccupation, ‖v.val z‖≤1) (z : JointOccupation) :
    ‖(word hd w v).val z‖≤wordBudget d w*(1+physicalFreeEnergy d m z)^w.length := by
  induction w generalizing z with
  | nil => simpa [wordBudget] using hv z
  | cons a w ih =>
    exact row_norm_le hd m a (word hd w v) z _ _ (wordBudget_nonneg hd w) ih

private theorem heat_power_bound {t e : ℝ} (ht : 0<t) (he : 0≤e) (n : ℕ) :
    (1+e)^n*exp (-t*e) ≤ t⁻¹^n*(n.factorial:ℝ)*exp t := by
  have hn : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hn).mp (pow_div_factorial_le_exp (t*(1+e))
    (by positivity) n)
  calc
    (1+e)^n*exp (-t*e) = t⁻¹^n*(t*(1+e))^n*exp (-t*e) := by
      rw [←mul_pow,←mul_assoc (t⁻¹),inv_mul_cancel₀ ht.ne',one_mul]
    _ ≤ t⁻¹^n*(exp (t*(1+e))*(n.factorial:ℝ))*exp (-t*e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (exp_pos _).le
    _ = _ := by
      rw [show t*(1+e)=t+t*e by ring,exp_add,show -t*e= -(t*e) by ring,exp_neg]
      field_simp

/-- Every finite word has an absolutely summable normalized Gibbs
diagonal, on the full joint occupation space. -/
theorem word_summable_norm {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (w : List Letter) :
    Summable (fun z : JointOccupation =>
      ‖(CARTrace.boltzmann β d m z:ℂ)*(word hd w (ket z)).val z‖) := by
  let t := β/2
  let D := t⁻¹^w.length*(w.length.factorial:ℝ)*exp t
  have ht : 0<t := half_pos hβ
  apply ((CARTrace.boltzmann_summable ht hd hm).mul_left (wordBudget d w*D)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro z
  let e := physicalFreeEnergy d m z
  have hs := word_coord_bound hd m w (ket z) (fun u => by
    rw [ket_coord]
    split <;> simp) z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤CARTrace.boltzmann β d m z from (exp_pos _).le)]
  calc
    _ ≤ exp (-β*e)*(wordBudget d w*(1+e)^w.length) :=
      mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ = wordBudget d w*((1+e)^w.length*exp (-t*e))*exp (-t*e) := by
      rw [show -β*e=(-t*e)+(-t*e) by dsimp [t]; ring,exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (heat_power_bound ht (physical_nonnegative d m z) w.length)
        (wordBudget_nonneg hd w)) (exp_pos _).le

def diagonal (β d m : ℝ) (X : Op) (z : JointOccupation) : ℂ :=
  (CARTrace.boltzmann β d m z:ℂ)*(X (ket z)).val z

def gibbs (β d m : ℝ) (X : Op) : ℂ :=
  (∑' z,diagonal β d m X z)/(CARTrace.partition β d m:ℂ)

theorem gibbs_sub {β d m : ℝ} {X Y : Op}
    (hX : Summable (diagonal β d m X)) (hY : Summable (diagonal β d m Y)) :
    gibbs β d m (X-Y)=gibbs β d m X-gibbs β d m Y := by
  unfold gibbs
  rw [←sub_div,←hX.tsum_sub hY]
  congr 1
  apply tsum_congr
  intro z
  change (CARTrace.boltzmann β d m z:ℂ)*((X (ket z)).val z-(Y (ket z)).val z)=_
  rw [mul_sub]
  rfl

theorem gibbs_smul (β d m : ℝ) (c : ℂ) (X : Op) :
    gibbs β d m (c • X)=c*gibbs β d m X := by
  unfold gibbs
  rw [←mul_div_assoc,←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro z
  change (CARTrace.boltzmann β d m z:ℂ)*(c*(X (ket z)).val z)=_
  exact mul_left_comm ..

theorem gibbs_one {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) :
    gibbs β d m 1=1 := by
  rw [gibbs,div_eq_iff (Complex.ofReal_ne_zero.mpr (CARTrace.partition_pos hβ hd hm).ne'),one_mul]
  have e (z : JointOccupation) : diagonal β d m 1 z=(CARTrace.boltzmann β d m z:ℂ) := by
    unfold diagonal
    rw [Module.End.one_apply,ket_coord,if_pos rfl,mul_one]
  simp only [e,←Complex.ofReal_tsum,CARTrace.partition]

private theorem boltzmann_raise (β d m : ℝ) (j : MaxwellMode) (z : JointOccupation) :
    CARTrace.boltzmann β d m (raise j z)=exp (-β*photonFrequency d j)*CARTrace.boltzmann β d m z := by
  unfold CARTrace.boltzmann
  rw [physicalFreeEnergy_raise,←exp_add]
  congr 1
  ring

private theorem empty_of_not_raise {j : MaxwellMode} {z : JointOccupation}
    (hz : z∉Set.range (raise j)) : z.2 j=0 := by
  by_contra hn
  exact hz ⟨lower j z,raise_lower j z hn⟩

/-- Reindexing the genuine Fock diagonal gives the Bose cyclicity
factors for both directions of the sharp oscillator transition. -/
theorem gibbs_cycle {d : ℝ} (hd : 0<d) (β m : ℝ) (j : MaxwellMode) (X : Op) :
    let q : ℂ := exp (-β*photonFrequency d j)
    gibbs β d m (X*annihilator hd j)=q*gibbs β d m (annihilator hd j*X) ∧
    gibbs β d m (creator hd j*X)=q*gibbs β d m (X*creator hd j) := by
  intro q
  have reindex (Y : Op) (hY : ∀ z : JointOccupation, z.2 j=0 → diagonal β d m Y z=0) :
      (∑' z,diagonal β d m Y z)=(∑' z,diagonal β d m Y (raise j z)) :=
    ((raise_injective j).tsum_eq (fun _ hn => by
      by_contra hz
      exact hn (hY _ (empty_of_not_raise hz)))).symm
  constructor
  · unfold gibbs
    rw [reindex _ (fun z hz => by simp [diagonal,annihilator_ket_empty hd j z hz]),
      ←mul_div_assoc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro z
    simp only [diagonal,Module.End.mul_apply,annihilator_ket_raise,map_smul,Submodule.coe_smul,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,annihilator_coord,boltzmann_raise,Complex.ofReal_mul]
    exact mul_assoc ..
  · unfold gibbs
    rw [reindex _ (fun z hz => by simp [diagonal,Module.End.mul_apply,creator_coord,hz]),
      ←mul_div_assoc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro z
    simp only [diagonal,Module.End.mul_apply,creator_coord,creator_ket,map_smul,Submodule.coe_smul,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_raise,boltzmann_raise,Complex.ofReal_mul]
    have e : ((raise j z).2 j:ℝ)=(z.2 j:ℝ)+1 := by simp [raise]
    rw [e]
    dsimp [q]
    ring

end UV.ThermalPair.PhotonTrace

import UV.ThermalPairInteractionRows

/-! The all-mode magnetic interaction as a strongly convergent vector sum on
the photon half-energy domain. The two rows use mutually adjoint current
coefficients; arbitrary complex orthonormal modes are allowed. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate

theorem graph_weight (d : ℝ) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) :
    HasSum (fun z => (1+photonEnergy d z)*‖ψ z‖^2) (graphSize d ψ^2) := by
  have hl : HasSum (fun z => ‖ψ z‖^2) (‖ψ‖^2) := by simpa using lp.hasSum_norm (p:=2) (by norm_num) ψ
  have hn : 0≤∑' z, photonEnergy d z*‖ψ z‖^2 := tsum_nonneg fun _ => mul_nonneg (photonEnergy_nonnegative ..) (sq_nonneg _)
  rw [graphSize,sq_sqrt (add_nonneg hn (sq_nonneg _))]
  simpa only [add_mul,one_mul,add_comm] using hψ.hasSum.add hl

def domain (d : ℝ) : Submodule ℂ MatterOccupation where
  carrier := {ψ | FinitePhotonEnergy d ψ}
  zero_mem' := by simpa [FinitePhotonEnergy] using (summable_zero : Summable (fun _ : JointOccupation => (0:ℝ)))
  add_mem' := by
    intro x y hx hy
    apply (((hx : FinitePhotonEnergy d x).add (hy : FinitePhotonEnergy d y)).mul_left 2).of_nonneg_of_le
      (fun z => mul_nonneg (photonEnergy_nonnegative ..) (sq_nonneg _))
    intro z
    change photonEnergy d z * ‖x z+y z‖^2 ≤ 2*(photonEnergy d z*‖x z‖^2+photonEnergy d z*‖y z‖^2)
    have h : ‖x z+y z‖^2 ≤ 2*(‖x z‖^2+‖y z‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans (by nlinarith [sq_nonneg (‖x z‖-‖y z‖)])
    exact (mul_le_mul_of_nonneg_left h (photonEnergy_nonnegative ..)).trans_eq (by ring)
  smul_mem' := by
    intro c x hx
    apply ((hx : FinitePhotonEnergy d x).mul_left (‖c‖^2)).congr
    intro z
    change ‖c‖^2*(photonEnergy d z*‖x z‖^2)=photonEnergy d z*‖c*x z‖^2
    rw [norm_mul,mul_pow]; ring

private def onePhoton (j : MaxwellMode) : FreeOccupation :=
  ⟨Finsupp.single (.inr j) 1, fun i => by simp [Finsupp.single_eq_of_ne]⟩

private theorem onePhoton_injective : Function.Injective onePhoton := by
  intro i j h
  have e : Finsupp.single (Sum.inr i : ComparisonMode) 1=Finsupp.single (Sum.inr j) (1:ℕ) := congrArg Subtype.val h
  exact Sum.inr_injective (Finsupp.single_left_injective one_ne_zero e)

/-- Exponential summability with both polarizations and all nonzero wave
numbers, extracted from the one-photon part of the free partition sum. -/
theorem photon_exponential {d r : ℝ} (hd : 0<d) (hr : 0<r) :
    Summable (fun j => exp (-r*photonFrequency d j)) := by
  have hs := (free_reference_gibbs (m:=1) hd zero_lt_one (show 0<2*r by positivity)).comp_injective onePhoton_injective
  apply hs.congr
  intro j
  change exp (-(2*r)*freeEnergy d 1 (onePhoton j)) = exp (-r*photonFrequency d j)
  apply congrArg Real.exp
  change -(2*r)*((Finsupp.single (.inr j : ComparisonMode) (1:ℕ)).sum (fun i n => (n:ℝ)*referenceEnergy d 1 i))=_
  rw [Finsupp.sum_single_index (by simp)]
  simp only [Nat.cast_one,one_mul,referenceEnergy,photonFrequency]
  ring

def budgetWeight (d r : ℝ) (j : MaxwellMode) := exp (-r*photonFrequency d j)*(2+sqrt (photonFrequency d j))

theorem budget_summable {d r : ℝ} (hd : 0<d) (hr : 0<r) : Summable (budgetWeight d r) := by
  have hs := (photon_exponential hd (half_pos hr)).mul_left (3+2/r)
  apply hs.of_nonneg_of_le (fun j => mul_nonneg (exp_pos _).le (by positivity))
  intro j
  let k := photonFrequency d j
  let a := r/2*k
  have hk : 0≤k := (photonFrequency_pos hd j).le
  have ha : 0≤a := mul_nonneg (half_pos hr).le hk
  have e : 1≤exp a := one_le_exp_iff.mpr ha
  have root : sqrt k≤1+k := by nlinarith [sq_nonneg (sqrt k-1),sq_sqrt hk]
  have hscale : a*(2/r)=k := by dsimp [a]; field_simp
  have ke : k≤(2/r)*exp a := calc
    _ = (2/r)*a := by rw [mul_comm,hscale]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (by positivity)
  have h : 2+sqrt k≤(3+2/r)*exp a := by nlinarith only [root,ke,e]
  change exp (-r*k)*(2+sqrt k)≤(3+2/r)*exp (-(r/2)*k)
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
  rw [←mul_assoc,mul_comm (exp (-r*k)) _,mul_assoc,←exp_add]
  congr 2
  dsimp [a]; ring

/-- The creation term uses the Fourier current and the annihilation term
uses its adjoint. This also handles complex traveling-wave coordinates. -/
def term {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation)
    (ψ : domain d) (j : MaxwellMode) : MatterOccupation :=
  ((g/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j):ℝ):ℂ) •
    (J j (creation hd ψ.val ψ.property j)+(J j).adjoint (photonAnnihilationRow hd ψ.val ψ.property j))

theorem term_bound {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (ψ : domain d) (j : MaxwellMode) :
    ‖term hd r g J ψ j‖≤(|g/sqrt 2| *M*graphSize d ψ.val)*budgetWeight d r j := by
  let k := photonFrequency d j
  let c := creation hd ψ.val ψ.property j
  let a := photonAnnihilationRow hd ψ.val ψ.property j
  let G := graphSize d ψ.val
  have h := row_bound hd ψ.val ψ.property j
  have n : ‖J j c+(J j).adjoint a‖≤M*(‖c‖+‖a‖) := by
    rw [mul_add]
    apply (norm_add_le _ _).trans
    exact add_le_add ((le_opNorm ..).trans (mul_le_mul_of_nonneg_right (hj j) (norm_nonneg _)))
      ((le_opNorm ..).trans (mul_le_mul_of_nonneg_right (by simpa using hj j) (norm_nonneg _)))
  have total : sqrt k*(‖c‖+‖a‖) ≤ (2+sqrt k)*G := by
    rw [mul_add]
    exact (add_le_add h.2 h.1).trans_eq (by ring)
  change ‖((g/sqrt 2*exp (-r*k)*sqrt k:ℝ):ℂ) • _‖≤_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ (|g/sqrt 2| *exp (-r*k)*sqrt k)*(M*(‖c‖+‖a‖)) := mul_le_mul_of_nonneg_left n (by positivity)
    _ = (|g/sqrt 2| *M*exp (-r*k))*(sqrt k*(‖c‖+‖a‖)) := by ring
    _ ≤ (|g/sqrt 2| *M*exp (-r*k))*((2+sqrt k)*G) := mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by dsimp only [budgetWeight,k,G]; ring

theorem term_absolute {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation) {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (ψ : domain d) :
    Summable (fun j => ‖term hd r g J ψ j‖) :=
  ((budget_summable hd hr).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound hd r g J hM hj ψ)

private theorem term_add {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation)
    (ψ φ : domain d) (j : MaxwellMode) : term hd r g J (ψ+φ) j=term hd r g J ψ j+term hd r g J φ j := by
  have a : photonAnnihilationRow hd (ψ+φ) (ψ+φ).property j=photonAnnihilationRow hd ψ ψ.property j+photonAnnihilationRow hd φ φ.property j := by
    apply lp.ext; funext ⟨S,n⟩; change _*((ψ.val _)+(φ.val _))=_*_+_*_; ring
  have c : creation hd (ψ+φ) (ψ+φ).property j=creation hd ψ ψ.property j+creation hd φ φ.property j := by
    apply lp.ext; funext z; change _*((ψ.val _)+(φ.val _))=_*_+_*_; ring
  simp only [term,Submodule.coe_add,a,c,map_add,smul_add]
  abel

private theorem term_smul {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation)
    (a : ℂ) (ψ : domain d) (j : MaxwellMode) : term hd r g J (a • ψ) j=a • term hd r g J ψ j := by
  have row : photonAnnihilationRow hd (a • ψ) (a • ψ).property j=a • photonAnnihilationRow hd ψ ψ.property j := by
    apply lp.ext; funext ⟨S,n⟩; change _*(a*ψ.val _)=a*(_*_); ring
  have c : creation hd (a • ψ) (a • ψ).property j=a • creation hd ψ ψ.property j := by
    apply lp.ext; funext z; change _*(a*ψ.val _)=a*(_*_); ring
  simp only [term,Submodule.coe_smul,row,c,map_smul,←smul_add,smul_comm a]

def operator {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation) {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) :
    domain d →ₗ[ℂ] MatterOccupation where
  toFun ψ := ∑' j, term hd r g J ψ j
  map_add' ψ φ := by simp only [term_add,(term_absolute hd hr g J hM hj ψ).of_norm.tsum_add (term_absolute hd hr g J hM hj φ).of_norm]
  map_smul' a ψ := by simp only [term_smul,(term_absolute hd hr g J hM hj ψ).of_norm.tsum_const_smul,RingHom.id_apply]

theorem operator_bound {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation) {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (ψ : domain d) :
    ‖operator hd hr g J hM hj ψ‖≤(|g/sqrt 2| *M*(∑' j, budgetWeight d r j))*graphSize d ψ.val := by
  apply (norm_tsum_le_tsum_norm (term_absolute hd hr g J hM hj ψ)).trans
  apply ((term_absolute hd hr g J hM hj ψ).tsum_le_tsum (term_bound hd r g J hM hj ψ) ((budget_summable hd hr).mul_left _)).trans_eq
  rw [tsum_mul_left]; ring

end UV.ThermalPair.Smeared.Interaction

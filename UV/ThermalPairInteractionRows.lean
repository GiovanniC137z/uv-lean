import UV.ThermalPairMaxwellForm

/-! Creation and annihilation on the fixed-volume Maxwell energy domain. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open UV.SectorPlane Real
open scoped ComplexInnerProductSpace ComplexConjugate

def raise (j : MaxwellMode) (z : JointOccupation) : JointOccupation :=
  (z.1,z.2+Finsupp.single j 1)

def lower (j : MaxwellMode) (z : JointOccupation) : JointOccupation :=
  (z.1,z.2-Finsupp.single j 1)

theorem raise_injective (j : MaxwellMode) : Function.Injective (raise j) := by
  intro z w h
  exact Prod.ext (Prod.ext_iff.mp h).1 (add_right_cancel (Prod.ext_iff.mp h).2)

@[simp] theorem lower_raise (j : MaxwellMode) (z : JointOccupation) : lower j (raise j z)=z := by
  simp [lower,raise]

theorem raise_lower (j : MaxwellMode) (z : JointOccupation) (hz : z.2 j≠0) : raise j (lower j z)=z := by
  refine Prod.ext (by rfl) ?_
  apply tsub_add_cancel_of_le
  intro i
  by_cases h : i=j
  · subst i; simpa using Nat.one_le_iff_ne_zero.mpr hz
  · change Finsupp.single j (1:ℕ) i ≤ z.2 i
    rw [Finsupp.single_eq_of_ne h]
    exact Nat.zero_le _

private theorem missing {j : MaxwellMode} {z : JointOccupation} (hz : z∉Set.range (raise j)) : z.2 j=0 :=
  by_contra fun h => hz ⟨lower j z,raise_lower j z h⟩

private theorem coefficients_sum (ψ : MatterOccupation) : HasSum (fun z => ‖ψ z‖^2) (‖ψ‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) ψ

private theorem weighted_sum {d : ℝ} (hd : 0<d) (ψ : MatterOccupation)
    (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) :
    HasSum (fun z => (z.2 j:ℝ)*‖ψ z‖^2) (‖photonAnnihilationRow hd ψ hψ j‖^2) := by
  apply (raise_injective j).hasSum_iff (fun z hz => by simp [missing hz]) |>.mp
  apply (coefficients_sum (photonAnnihilationRow hd ψ hψ j)).congr_fun
  rintro ⟨S,n⟩
  simp [raise,photonAnnihilationRow_apply,mul_pow,Complex.norm_real,abs_of_nonneg (sqrt_nonneg _),
    sq_sqrt (by positivity : 0≤(n j:ℝ)+1)]

def creationEntry (j : MaxwellMode) (ψ : MatterOccupation) (z : JointOccupation) : ℂ :=
  (sqrt (z.2 j:ℝ):ℂ)*ψ (lower j z)

private theorem creation_sum {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) :
    HasSum (fun z => ‖creationEntry j ψ z‖^2) (‖photonAnnihilationRow hd ψ hψ j‖^2+‖ψ‖^2) := by
  apply (raise_injective j).hasSum_iff (fun z hz => by simp [creationEntry,missing hz]) |>.mp
  apply ((weighted_sum hd ψ hψ j).add (coefficients_sum ψ)).congr_fun
  intro z
  simp [creationEntry,raise,lower,mul_pow,Complex.norm_real,abs_of_nonneg (sqrt_nonneg _),
    add_mul]

def creation {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) : MatterOccupation :=
  ⟨creationEntry j ψ,memℓp_gen (by simpa using (creation_sum hd ψ hψ j).summable)⟩

theorem creation_square {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) :
    ‖creation hd ψ hψ j‖^2=‖photonAnnihilationRow hd ψ hψ j‖^2+‖ψ‖^2 :=
  (coefficients_sum (creation hd ψ hψ j)).unique (creation_sum hd ψ hψ j)

theorem row_adjoint {d : ℝ} (hd : 0<d) (x y : MatterOccupation)
    (hx : FinitePhotonEnergy d x) (hy : FinitePhotonEnergy d y) (j : MaxwellMode) :
    ⟪creation hd x hx j,y⟫=⟪x,photonAnnihilationRow hd y hy j⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,
    ←(raise_injective j).tsum_eq (f:=fun z => inner ℂ (creation hd x hx j z) (y z)) (fun z hz => ?_)]
  · apply tsum_congr
    rintro ⟨S,n⟩
    change inner ℂ (creationEntry j x (raise j (S,n))) (y (raise j (S,n)))=inner ℂ (x (S,n)) (photonAnnihilationRow hd y hy j (S,n))
    simp [creationEntry,photonAnnihilationRow_apply,raise,lower,RCLike.inner_apply,mul_left_comm,mul_comm]
  · by_contra h
    apply hz
    change inner ℂ (creationEntry j x z) (y z)=0
    simp [creationEntry,missing h]

/-- The diagonal photon half-energy norm, written as its actual occupation
sum. The unit contribution is included for creation out of the vacuum. -/
def graphSize (d : ℝ) (ψ : MatterOccupation) :=
  sqrt ((∑' z, photonEnergy d z * ‖ψ z‖^2)+‖ψ‖^2)

theorem photonEnergy_nonnegative (d : ℝ) (z : JointOccupation) : 0≤photonEnergy d z :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))

private theorem graph_square (d : ℝ) (ψ : MatterOccupation) :
    graphSize d ψ^2=(∑' z, photonEnergy d z * ‖ψ z‖^2)+‖ψ‖^2 :=
  sq_sqrt (add_nonneg (tsum_nonneg fun _ => mul_nonneg (photonEnergy_nonnegative ..) (sq_nonneg _)) (sq_nonneg _))

theorem row_bound {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) :
    sqrt (photonFrequency d j)*‖photonAnnihilationRow hd ψ hψ j‖ ≤ graphSize d ψ ∧
    sqrt (photonFrequency d j)*‖creation hd ψ hψ j‖ ≤ (1+sqrt (photonFrequency d j))*graphSize d ψ := by
  let k := photonFrequency d j
  let a := ‖photonAnnihilationRow hd ψ hψ j‖
  let c := ‖creation hd ψ hψ j‖
  let E := ∑' z, photonEnergy d z * ‖ψ z‖^2
  let G := graphSize d ψ
  have hE : 0≤E := tsum_nonneg fun _ => mul_nonneg (photonEnergy_nonnegative ..) (sq_nonneg _)
  have hG : 0≤G := sqrt_nonneg _
  have hl : k*a^2≤E := le_hasSum (photon_rows_energy hd hψ) j (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have g2 : G^2=E+‖ψ‖^2 := graph_square d ψ
  have b : sqrt k*a≤G := by
    apply le_of_sq_le_sq _ hG
    rw [mul_pow,sq_sqrt (photonFrequency_pos hd _).le,g2]
    linarith [sq_nonneg ‖ψ‖]
  have n : ‖ψ‖≤G := le_of_sq_le_sq (by linarith) hG
  have co : c≤a+‖ψ‖ := by
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hc : c^2=a^2+‖ψ‖^2 := creation_square hd ψ hψ j
    nlinarith [mul_nonneg (norm_nonneg (photonAnnihilationRow hd ψ hψ j)) (norm_nonneg ψ)]
  refine ⟨b,?_⟩
  change sqrt k*c≤(1+sqrt k)*G
  calc
    _ ≤ sqrt k*(a+‖ψ‖) := mul_le_mul_of_nonneg_left co (sqrt_nonneg _)
    _ = sqrt k*a+sqrt k*‖ψ‖ := mul_add ..
    _ ≤ G+sqrt k*G := add_le_add b (mul_le_mul_of_nonneg_left n (sqrt_nonneg _))
    _ = _ := by ring

end UV.ThermalPair.Smeared.Interaction

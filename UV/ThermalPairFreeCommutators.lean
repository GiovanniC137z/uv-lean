import UV.ThermalPairFreeEnergy
import UV.ThermalPairWeakCanonical

/-! The exact weak commutators of the free kinetic diagonal with the two
oscillator rows. These formulas use a single application of the kinetic
and field operators to each vector. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real
open scoped ComplexInnerProductSpace ComplexConjugate

theorem photonEnergy_raise (d : ℝ) (j : MaxwellMode) (z : JointOccupation) :
    photonEnergy d (raise j z)=photonEnergy d z+photonFrequency d j := by
  unfold photonEnergy
  change (z.2+Finsupp.single j 1).sum _=_
  rw [Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by push_cast; ring)]
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem physicalFreeEnergy_raise (d m : ℝ) (j : MaxwellMode) (z : JointOccupation) :
    physicalFreeEnergy d m (raise j z)=physicalFreeEnergy d m z+photonFrequency d j := by
  rw [physicalFreeEnergy,photonEnergy_raise,physicalFreeEnergy,add_assoc]
  rfl

/-- The annihilation commutator as a quadratic form, allowing inputs in
the full domain of the free kinetic operator. -/
theorem free_annihilation_commutator {d : ℝ} (hd : 0<d) (m : ℝ)
    (j : MaxwellMode) (x y : domain d) (Kx Ky : MatterOccupation)
    (hx : ∀ z, Kx z=(physicalFreeEnergy d m z:ℂ)*x.val z)
    (hy : ∀ z, Ky z=(physicalFreeEnergy d m z:ℂ)*y.val z) :
    ⟪Kx,annihilationMap hd j y⟫-⟪creationMap hd j x,Ky⟫ =
      (-(photonFrequency d j:ℂ))*⟪x.val,annihilationMap hd j y⟫ := by
  let α := annihilationMap hd j y
  let β := creationMap hd j x
  have hb (z : JointOccupation) (h : z∉Set.range (raise j)) : ⟪β z,Ky z⟫=0 := by
    have h0 : z.2 j=0 := by
      by_contra hn
      exact h ⟨lower j z,raise_lower j z hn⟩
    change ⟪creationEntry j x.val z,Ky z⟫=0
    simp [creationEntry,h0]
  have mid : ⟪β,Ky⟫ = ∑' z : JointOccupation, ⟪β (raise j z),Ky (raise j z)⟫ := by
    rw [lp.inner_eq_tsum]
    exact ((raise_injective j).tsum_eq (fun z hz => by by_contra hn; exact hz (hb z hn))).symm
  have terms (z : JointOccupation) : ⟪β (raise j z),Ky (raise j z)⟫ =
      ⟪Kx z,α z⟫+(photonFrequency d j:ℂ)*⟪x.val z,α z⟫ := by
    change ⟪creationEntry j x.val (raise j z),Ky (raise j z)⟫ =
      ⟪Kx z,photonAnnihilationRow hd y.val y.property j z⟫ +
        (photonFrequency d j:ℂ)*⟪x.val z,photonAnnihilationRow hd y.val y.property j z⟫
    rw [hy,hx,physicalFreeEnergy_raise,photonAnnihilationRow_apply]
    rw [creationEntry,lower_raise]
    simp only [raise,Finsupp.add_apply,Finsupp.single_eq_same,
      Nat.cast_add,Nat.cast_one,Complex.ofReal_add,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  change ⟪Kx,α⟫-⟪β,Ky⟫=_
  rw [mid]
  simp_rw [terms]
  rw [(lp.summable_inner Kx α).tsum_add ((lp.summable_inner x.val α).mul_left _),
    tsum_mul_left,←lp.inner_eq_tsum,←lp.inner_eq_tsum]
  ring

/-- The creation commutator is the conjugate adjoint form of annihilation. -/
theorem free_creation_commutator {d : ℝ} (hd : 0<d) (m : ℝ)
    (j : MaxwellMode) (x y : domain d) (Kx Ky : MatterOccupation)
    (hx : ∀ z, Kx z=(physicalFreeEnergy d m z:ℂ)*x.val z)
    (hy : ∀ z, Ky z=(physicalFreeEnergy d m z:ℂ)*y.val z) :
    ⟪Kx,creationMap hd j y⟫-⟪annihilationMap hd j x,Ky⟫ =
      (photonFrequency d j:ℂ)*⟪x.val,creationMap hd j y⟫ := by
  have e := congrArg conj (free_annihilation_commutator hd m j y x Ky Kx hy hx)
  simp only [map_sub,map_mul,map_neg,Complex.conj_ofReal,inner_conj_symm] at e
  have adj : ⟪annihilationMap hd j x,y.val⟫=⟪x.val,creationMap hd j y⟫ := by
    have e := congrArg conj (row_adjoint hd y.val x.val y.property x.property j)
    simpa only [inner_conj_symm] using e.symm
  rw [adj] at e
  linear_combination -e

end UV.ThermalPair.Smeared.Interaction

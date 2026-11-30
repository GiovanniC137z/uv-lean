import UV.ThermalPairInteraction
import UV.ThermalFreeDiagonal

/-! Identification of the normal-ordered free reference and the physical
free energy on the same matter-photon occupation space. -/
noncomputable section
namespace UV.ThermalPair.Smeared
open Real UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal

def matterEnergy (d m : ℝ) (z : JointOccupation) : ℝ :=
  (Finsupp.indicator z.1 (fun _ _ => 1) : PairFermionMode →₀ ℕ).sum
    (fun i n => (n:ℝ)*referenceEnergy d m (.inl i))

def physicalFreeEnergy (d m : ℝ) (z : JointOccupation) :=
  matterEnergy d m z + photonEnergy d z

/-- The comparison trace retains the same labels and half the photon
energy. The actual free Hamiltonian uses the whole photon energy. -/
theorem reference_split (d m : ℝ) (z : JointOccupation) :
    freeEnergy d m (freeOccupationEquiv z) = matterEnergy d m z+photonEnergy d z/2 := by
  unfold freeEnergy
  change ((Finsupp.indicator z.1 (fun _ _ => 1) : PairFermionMode →₀ ℕ).sumElim z.2).sum _ = _
  rw [Finsupp.sum_sumElim]
  congr 1
  simp only [Function.comp_apply,referenceEnergy,photonEnergy,Finsupp.sum,photonFrequency,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matter_energy_nonnegative (d m : ℝ) (z : JointOccupation) : 0≤matterEnergy d m z := by
  unfold matterEnergy Finsupp.sum referenceEnergy
  positivity

theorem photon_le_physical (d m : ℝ) (z : JointOccupation) :
    photonEnergy d z≤physicalFreeEnergy d m z :=
  le_add_of_nonneg_left (matter_energy_nonnegative d m z)

theorem physical_nonnegative (d m : ℝ) (z : JointOccupation) : 0≤physicalFreeEnergy d m z :=
  (Interaction.photonEnergy_nonnegative d z).trans (photon_le_physical d m z)

theorem reference_le_physical (d m : ℝ) (z : JointOccupation) :
    freeEnergy d m (freeOccupationEquiv z)≤physicalFreeEnergy d m z := by
  rw [reference_split,physicalFreeEnergy]
  linarith only [Interaction.photonEnergy_nonnegative d z]

theorem physical_finite_sublevel {d m : ℝ} (hd : 0<d) (hm : 0<m) (c : ℝ) :
    {z : JointOccupation | physicalFreeEnergy d m z≤c}.Finite := by
  have fin := (free_energy_finite_sublevel hd hm c).preimage freeOccupationEquiv.injective.injOn
  exact fin.subset (fun z hz => (reference_le_physical d m z).trans hz)

private theorem pair_reindex_mem (x : MatterOccupation) :
    Memℓp (fun a : FreeOccupation => x (freeOccupationEquiv.symm a)) 2 := by
  apply memℓp_gen
  exact freeOccupationEquiv.symm.summable_iff.mpr (lp.memℓp x |>.summable (by norm_num))

private theorem comparison_reindex_mem (x : OccupationHilbert FreeOccupation) :
    Memℓp (fun z : JointOccupation => x (freeOccupationEquiv z)) 2 := by
  apply memℓp_gen
  exact freeOccupationEquiv.summable_iff.mpr (lp.memℓp x |>.summable (by norm_num))

/-- The basis used for Gibbs comparison is the exact free occupation basis
on the Hilbert space of the interacting matter and photon fields. -/
def comparisonBasis : HilbertBasis FreeOccupation ℂ MatterOccupation :=
  ⟨{
    toFun := fun x => ⟨_,pair_reindex_mem x⟩
    invFun := fun x => ⟨_,comparison_reindex_mem x⟩
    left_inv := by intro x; ext z; exact congrArg (fun i => x i) (freeOccupationEquiv.symm_apply_apply z)
    right_inv := by intro x; ext z; exact congrArg (fun i => x i) (freeOccupationEquiv.apply_symm_apply z)
    map_add' := by intro x y; ext z; rfl
    map_smul' := by intro c x; ext z; rfl
    norm_map' := by
      intro x
      change ‖(⟨_,pair_reindex_mem x⟩ : OccupationHilbert FreeOccupation)‖=‖x‖
      simp only [lp.norm_eq_tsum_rpow (p := 2) (by norm_num)]
      congr 1
      exact freeOccupationEquiv.symm.tsum_eq (fun z : JointOccupation => ‖x z‖ ^ (2:ℝ≥0∞).toReal)
    }⟩

theorem comparison_basis_coordinate (x : MatterOccupation) (z : JointOccupation) :
    ⟪comparisonBasis (freeOccupationEquiv z),x⟫=x z := by
  rw [←HilbertBasis.repr_apply_apply]
  change x (freeOccupationEquiv.symm (freeOccupationEquiv z))=x z
  rw [Equiv.symm_apply_apply]

end UV.ThermalPair.Smeared

import UV.CTGaugeSew
import UV.CTRootedSea
import UV.PairCurvatureVacuum

/-! Onsite polarization and the empty particle-hole Fock vacuum.
Multiplication is local in position and scalar in the grading slots. -/
noncomputable section
namespace UV.SectorPlane.GradedHopping
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]
  (A : GradedHopping ι) (Y : J→ThinCurrentPlane) (α : ThinCurrentPlane→ℝ)

def ctOccupied := (2:ℂ)⁻¹ • (1-A.beta)

theorem ct_occupied_projection :
    A.ctOccupied.IsHermitian ∧ A.beta*A.ctOccupied = -A.ctOccupied ∧
    A.ctOccupied*A.ctOccupied=A.ctOccupied := by
  have hb : A.beta*A.ctOccupied = -A.ctOccupied := by
    rw [ctOccupied,mul_smul_comm,mul_sub,A.involution,mul_one,←neg_sub,smul_neg]
  refine ⟨?_,hb,?_⟩
  · simp [Matrix.IsHermitian,ctOccupied,A.betaHermitian.eq]
  · conv_lhs => lhs; unfold ctOccupied
    rw [smul_mul_assoc,sub_mul,one_mul,hb,sub_neg_eq_add,←two_smul ℂ,
      inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)]

theorem ct_occupied_iff (w : ι→ℂ) :
    A.ctOccupied *ᵥ w = w ↔ A.beta *ᵥ w = -w := by
  constructor
  · intro h
    conv_lhs => rhs; rw [←h]
    rw [mulVec_mulVec,A.ct_occupied_projection.2.1,neg_mulVec,h]
  · intro h
    rw [ctOccupied,smul_mulVec,sub_mulVec,one_mulVec,h,sub_neg_eq_add,←two_smul ℂ,
      inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)]

theorem ct_gauge_projection (w : J→ι→ℂ) (j : J) :
    A.ctOccupied *ᵥ (ctCharge Y α j • w j) = ctCharge Y α j • (A.ctOccupied *ᵥ w j) :=
  mulVec_smul _ _ _

def ctSector (A : GradedHopping ι) (J : Type*) (c : ℂ) : Submodule ℂ (J→ι→ℂ) where
  carrier := {w | ∀ j, A.beta *ᵥ w j = c • w j}
  zero_mem' := by simp
  add_mem' := by
    intro w v hw hv j
    simp only [Pi.add_apply,mulVec_add,hw j,hv j,smul_add]
  smul_mem' := by
    intro a w hw j
    simp only [Pi.smul_apply,mulVec_smul,hw j]
    exact smul_comm _ _ _

def ctSectorAction (c : ℂ) : A.ctSector J c ≃ₗ[ℂ] A.ctSector J c where
  toFun w := ⟨fun j => ctCharge Y α j • w.val j, fun j => by
    rw [mulVec_smul,w.property j,smul_comm]⟩
  invFun w := ⟨fun j => (ctCharge Y α j)⁻¹ • w.val j,fun j => by
    rw [mulVec_smul,w.property j,smul_comm]⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    exact inv_smul_smul₀ (ct_charge_ne Y α j) _
  right_inv w := by
    apply Subtype.ext
    funext j
    exact smul_inv_smul₀ (ct_charge_ne Y α j) _
  map_add' w v := by
    apply Subtype.ext
    funext j
    exact smul_add _ _ _
  map_smul' a w := by
    apply Subtype.ext
    funext j
    exact smul_comm (ctCharge Y α j) a (w.val j)

abbrev CTExcitations (A : GradedHopping ι) (J : Type*) :=
  A.ctSector J 1 × Module.Dual ℂ (A.ctSector J (-1))

/-- The hole carries the contragredient action on the occupied sector. -/
def ctPolarized : A.CTExcitations J ≃ₗ[ℂ] A.CTExcitations J :=
  (A.ctSectorAction Y α 1).prodCongr (A.ctSectorAction Y α (-1)).symm.dualMap

def CTGaugeVacuumFixed {M : Type*} [AddCommGroup M] [Module ℂ M] (S : M ≃ₗ[ℂ] M) : Prop :=

    ExteriorAlgebra.map S.toLinearMap
      (1 : FermionWick.Fock M)=1 ∧
    ∀ z : FermionWick.Fock M,
      FermionWick.vacuum (ExteriorAlgebra.map S.toLinearMap z) =
      FermionWick.vacuum z

theorem ct_gauge_vacuum : CTGaugeVacuumFixed (A.ctPolarized Y α) :=
  PairCurvature.Vacuum.free_transfer_vacuum _

end UV.SectorPlane.GradedHopping

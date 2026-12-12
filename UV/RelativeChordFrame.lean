import UV.RelativeChordModes

/-! Coordinates on a flat period cell of the locked Euclidean plane. The
basis consists of position periods. Its reciprocal map already includes 2π.
All lengths and adjoints are taken in the original orthonormal frame. -/
noncomputable section
namespace UV.RelativeSoft
open UV.FurtherCurvatureShell Real UV.RevisionCurvatureDeterminant
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace

structure ChordFrame where
  basis : NormalReciprocalBasis
  map : V →L[ℝ] V
  pair : ∀ i x, ⟪basis i,map x⟫ = 2*π*x i

namespace ChordFrame

/-- No orthogonality or arithmetic constraint on the four periods. -/
def ofBasis (b : NormalReciprocalBasis) : ChordFrame where
  basis := b
  map := (2*π) • ContinuousLinearMap.adjoint
    (b.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.refl _)).toContinuousLinearEquiv.toContinuousLinearMap
  pair := by
    intro i x
    rw [ContinuousLinearMap.smul_apply,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
    simp [EuclideanSpace.inner_single_left]

variable (D : ChordFrame)

def mom (k : TorusMode) := D.map (ChargedDirichlet.modeVector k)

theorem injective : Function.Injective D.map := by
  intro x y h
  ext i
  apply mul_left_cancel₀ (by positivity : (2:ℝ)*π≠0)
  rw [←D.pair,←D.pair,h]

theorem mom_inj : Function.Injective D.mom := by
  intro x y h
  have E := D.injective h
  funext i
  have : (x i : ℝ) = (y i : ℝ) := congrArg (fun a : V => a i) E
  exact_mod_cast this

@[simp] theorem zero : D.mom 0 = 0 := by
  rw [mom,show ChargedDirichlet.modeVector 0=0 by ext; simp [ChargedDirichlet.modeVector],map_zero]

theorem sub (k l : TorusMode) : D.mom (k-l) = D.mom k-D.mom l := by
  unfold mom
  rw [←map_sub]
  congr 1
  ext
  simp [ChargedDirichlet.modeVector]

def equiv : V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective D.map.toLinearMap
    ⟨D.injective,LinearMap.injective_iff_surjective.mp D.injective⟩).toContinuousLinearEquiv

def gap := (1+‖D.equiv.symm.toContinuousLinearMap‖)⁻¹

theorem gap_pos : 0 < D.gap := by unfold gap; positivity

theorem lower (k : TorusMode) : D.gap*latticeFrequency k ≤ ‖D.mom k‖ := by
  rw [←ChargedDirichlet.mode_length]
  let x := ChargedDirichlet.modeVector k
  have h := D.equiv.symm.toContinuousLinearMap.le_opNorm (D.equiv x)
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
  unfold gap
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem upper (k : TorusMode) : ‖D.mom k‖ ≤ ‖D.map‖*latticeFrequency k := by
  rw [←ChargedDirichlet.mode_length]
  exact D.map.le_opNorm _

def dilate {L : ℝ} (hL : 0<L) : ChordFrame where
  basis := D.basis.map (LinearEquiv.smulOfNeZero ℝ V L hL.ne').symm
  map := L • D.map
  pair := by
    intro i x
    let A := LinearEquiv.smulOfNeZero ℝ V L hL.ne'
    have h : L • (A.symm (D.basis i)) = D.basis i := A.apply_symm_apply _
    rw [Module.Basis.map_apply,ContinuousLinearMap.smul_apply,real_inner_smul_right,
      ←real_inner_smul_left,h,D.pair]

theorem dilate_mom {L : ℝ} (hL : 0<L) (k : TorusMode) :
    (D.dilate hL).mom k = L • D.mom k := rfl

open UV.FurtherOptical

/-- The lower singular bound is used only for the summable majorant.
The actual propagator is always evaluated at the physical momentum. -/
theorem spin_sum {m σ A B : ℝ} (hm : 0<m) (hs : σ∈Set.Ioc (0:ℝ) 1) (hA : 0≤A)
    (Y : TorusMode→TorusMode→DiracMatrix) (columns : ∀ k,Summable fun j => chargeInclusiveSquare (Y j k)) :
    let M := fun k => ∑' j,chargeInclusiveSquare (Y j k)
    let H := fun j k => chargeInclusiveSquare (Y j k*freeDiracPropagator m (D.mom k))
    (∀ k,M k≤A/σ^2) → Summable M → (∑' k,M k)≤B/σ^6 →
    (∀ k,Summable fun j => H j k) ∧ Summable (fun k => ∑' j,H j k) ∧
      (∑' k,∑' j,H j k)≤(A/m^2+80*A/D.gap^4+B)/σ^4 := by
  intro M H col sm total
  have mpos k : 0≤M k := tsum_nonneg fun j => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
  have h := relative_chord_resolvent_cost hm D.gap_pos hs hA M mpos col sm total
  let w := fun k => (‖D.mom k‖^2+m^2)⁻¹
  have le (k) : M k*w k ≤ M k*relativeResolventWeight m D.gap k := by
    have n := norm_nonneg (ChargedDirichlet.modeVector k)
    rw [ChargedDirichlet.mode_length] at n
    have hp := D.gap_pos
    apply mul_le_mul_of_nonneg_left _ (mpos k)
    unfold w relativeResolventWeight
    rw [add_comm (‖D.mom k‖^2)]
    exact inv_anti₀ (by positivity) (add_le_add_left (pow_le_pow_left₀ (by positivity) (D.lower k) _) _)
  have s := h.1.of_nonneg_of_le (fun k => mul_nonneg (mpos k) (by unfold w; positivity)) le
  have iden (j k) : H j k=chargeInclusiveSquare (Y j k)*w k :=
    relative_chord_spin_block_at hm _ _
  simp only [iden,tsum_mul_right]
  exact ⟨fun k => (columns k).mul_right _,s,(s.tsum_le_tsum le h.1).trans h.2⟩

end ChordFrame
end UV.RelativeSoft

import UV.OpticalEndpointArbitraryFibre

/-! Both off-diagonal spatial blocks become the same Hermitian corner. The unused complement is killed on each side, so it contributes an identity diagonal in the Schur matrix. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.FixedShell UV.FurtherOptical UV.ExpandedFredholm Clifford
open scoped Matrix Matrix.Norms.L2Operator

def corner (z:Spatial) : Spin := particle*alpha z*bridge

theorem particle_star : particleᴴ=particle := by
  have h:betaᴴ=beta:=slash_adjoint _
  rw [particle_expr,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_one,h]
  simp

theorem swap_ph : bridge*particle=hole*bridge := bridge_band false
theorem swap_hp : bridge*hole=particle*bridge := bridge_band true
theorem alpha_ph (z:Spatial) : alpha z*particle=hole*alpha z := alpha_band z false
theorem alpha_hp (z:Spatial) : alpha z*hole=particle*alpha z := alpha_band z true

theorem corner_star (z:Spatial) : (corner z)ᴴ=corner z := by
  have h:(alpha z)ᴴ=alpha z:=slash_adjoint _
  rw [corner,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,bridge_adjoint,h,particle_star,
    alpha_ph,←Matrix.mul_assoc,swap_hp,Matrix.mul_assoc,bridge_alpha,Matrix.mul_assoc]

theorem corner_projection (z:Spatial) :
    particle*corner z=corner z ∧ corner z*particle=corner z ∧
      hole*corner z=0 ∧ corner z*hole=0 := by
  have a:particle*corner z=corner z:=by rw [corner,←Matrix.mul_assoc,←Matrix.mul_assoc,particle_sq]
  have b:corner z*particle=corner z:=by
    simpa only [Matrix.conjTranspose_mul,corner_star,particle_star] using congrArg Matrix.conjTranspose a
  exact ⟨a,b,by rw [←a,←Matrix.mul_assoc,hole_particle,zero_mul],
    by rw [←b,Matrix.mul_assoc,particle_hole,mul_zero]⟩

theorem corner_reconstruct (z:Spatial) :
    corner z*bridge=particle*alpha z ∧ bridge*corner z=hole*alpha z ∧
    corner z*bridge+bridge*corner z=alpha z := by
  have a:corner z*bridge=particle*alpha z:=by rw [corner,Matrix.mul_assoc,bridge_square,mul_one]
  have b:bridge*corner z=hole*alpha z:=by
    rw [corner,←Matrix.mul_assoc,←Matrix.mul_assoc,swap_ph,Matrix.mul_assoc hole,
      bridge_alpha,Matrix.mul_assoc hole,Matrix.mul_assoc (alpha z),bridge_square,mul_one]
  exact ⟨a,b,by rw [a,b,←add_mul,spin_pair,one_mul]⟩

theorem corner_odd (z:Spatial) : corner (-z)= -corner z := by
  have h:alpha (-z)= -alpha z:=map_neg alphaMap z
  rw [corner,h,mul_neg,neg_mul];rfl

theorem corner_bound (z:Spatial) (i j:Slot) : ‖corner z i j‖≤‖z‖ := by
  refine (spin_bound ..).trans ((norm_mul_le _ _).trans ?_)
  rw [bridge_norm,mul_one]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right particle_norm (norm_nonneg _)).trans_eq
    (by rw [one_mul,alpha_norm]))

theorem corner_ct (i j:Slot) : Continuous (fun z=>corner z i j) :=
  (readSpin i j).continuous.comp ((continuous_const.mul alpha_cont).mul continuous_const)


end AllStrength

end UV.OpticalMoment

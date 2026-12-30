import UV.LocalNormalSpectrumProduct

/-! The probes obtained by integrating the original field against a region eigenbasis have independent Gaussian laws with the computed eigenvalues. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable (H : Packet h) (m : 0 < M) (D : Region)
    (e : HilbertBasis J ℝ (Samples D)) {w : J → ℝ}

def modeRead (j : J) := (analysis H m D).adjoint (e j)

theorem mode_pair (r : ∀ j, covariance H m D (e j) = w j • e j) (i j : J) :
    ⟪modeRead H m D e i,modeRead H m D e j⟫_ℝ = if i=j then w j else 0 := by
  rw [modeRead,modeRead,←covariance_form,r,inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]
  split <;> simp

theorem mode_power (r : ∀ j, covariance H m D (e j) = w j • e j)
    (p : ∀ j, 0 ≤ w j) (s : Finset J) (c : s → ℝ) :
    ‖∑ j : s, c j • modeRead H m D e j‖^2 = power (fun j => c j * √(w j)) := by
  have k (i j : s) : ⟪modeRead H m D e i,modeRead H m D e j⟫_ℝ =
      if i=j then w j else 0 := by
    by_cases h : i=j
    · subst j; rw [mode_pair H m D e r,if_pos rfl,if_pos rfl]
    rw [mode_pair H m D e r,if_neg (fun e => h (Subtype.ext e)),if_neg h]
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,k]
  simp only [power,mul_pow,fun i => sq_sqrt (p i)]
  simp [mul_ite,←mul_assoc,pow_two]

theorem mode_price [Countable I] (b : HilbertBasis I ℝ G) (T : Space →ₗᵢ[ℝ] G)
    (r : ∀ j, covariance H m D (e j) = w j • e j) (p : ∀ j, 0 ≤ w j)
    {ε : ℝ} (u : ∀ j, 4*ε*w j ≤ 1) (s : Finset J) :
    (∫ x, exp (ε*∑ j ∈ s, (fieldVar b (T (modeRead H m D e j)) x)^2) ∂white I) =
      exp (∑ j ∈ s, price ε (w j)) := by
  have sw (g : J → ℝ) : (∑ j ∈ s, g j) = ∑ j : s, g j := by
    exact (Finset.sum_attach s g).symm
  simp_rw [sw]
  exact
    joint_price b (fun j : s => T (modeRead H m D e j)) (fun j : s => w j)
      (fun c => by
        simp only [←T.map_smul,←map_sum,T.norm_map]
        exact mode_power H m D e r p s c) (fun j => p j) (fun j => u j)

end UV.LocalNormal.Spectrum

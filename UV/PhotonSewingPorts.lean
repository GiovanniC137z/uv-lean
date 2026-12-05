import UV.PhotonSewingResponse
import UV.SectorPlaneGaugeData
import UV.ExpandedHilbertSchmidtPreparation

/-! Euclidean specialization of the response bound on the reconstructed
sector plane, with the measured covariance square root and the unit physical
polarization. The port space can already be the transverse subspace. -/
noncomputable section
open UV.SectorPlane MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
namespace UV.PhotonSewing

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def portRoot (q : EuclideanPlaneMomentum) (C : H →L[ℂ] H) : H →L[ℂ] H :=
  ((‖q‖⁻¹:ℝ):ℂ) • CFC.sqrt C

def portInsertion (q : EuclideanPlaneMomentum) (C K : H →L[ℂ] H) : H →L[ℂ] H :=
  portRoot q C * K * portRoot q C

def portVector (C : H →L[ℂ] H) (u : UnitVector H) : H := CFC.sqrt C (u:H)

def portCovariance (q : EuclideanPlaneMomentum) (C K : H →L[ℂ] H) (u : UnitVector H) (z : ℂ) :=
  ((‖q‖^2:ℝ):ℂ)⁻¹ * inner ℂ (portVector C u)
    (Ring.inverse (1+z • portInsertion q C K) (portVector C u))

theorem port_free (q : EuclideanPlaneMomentum) (C K : H →L[ℂ] H) (positive : C.IsPositive)
    (u : UnitVector H) :
    portRoot q C * portRoot q C=((‖q‖^2:ℝ):ℂ)⁻¹ • C ∧
    portCovariance q C K u 0=((‖q‖^2:ℝ):ℂ)⁻¹ * inner ℂ (u:H) (C (u:H)) := by
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg C)
  have hstar : (CFC.sqrt C).adjoint=CFC.sqrt C := hs.isSelfAdjoint
  have sq := CFC.sqrt_mul_sqrt_self C ((ContinuousLinearMap.nonneg_iff_isPositive C).mpr positive)
  constructor
  · unfold portRoot
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,sq]
    congr 1; push_cast; ring
  · simp only [portCovariance,zero_smul,add_zero,Ring.inverse_one,one_apply,portVector]
    rw [←hstar,adjoint_inner_left,hstar]
    rw [←mul_apply,sq]

section Law
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For each nonzero momentum the actual fixed-law first variation is
averaged over the same geometric record that occurs in the ring. -/
theorem physical_ring (q : EuclideanPlaneMomentum) (hq : q≠0) (basis : HilbertBasis ι ℂ H)
    (C K : Ω→H →L[ℂ] H) (u : Ω→UnitVector H)
    (hs : ∀ᵐ ξ ∂μ,Summable fun i => ‖portInsertion q (C ξ) (K ξ) (basis i)‖^2)
    (hfour : MemLp (fun ξ => ‖portVector (C ξ) (u ξ)‖^2) 2 μ)
    (hring : MemLp (fun ξ => Real.sqrt (hsSquare basis (portInsertion q (C ξ) (K ξ)))) 2 μ)
    (hm : AEStronglyMeasurable (fun ξ => inner ℂ (portVector (C ξ) (u ξ))
      (portInsertion q (C ξ) (K ξ) (portVector (C ξ) (u ξ)))) μ) :
    ‖((‖q‖^2:ℝ):ℂ) * (∫ ξ,deriv (portCovariance q (C ξ) (K ξ) (u ξ)) 0 ∂μ)‖^2 ≤
      (∫ ξ,‖portVector (C ξ) (u ξ)‖^4 ∂μ)*
        (∫ ξ,hsSquare basis (portInsertion q (C ξ) (K ξ)) ∂μ) := by
  let X : ℂ := ((‖q‖^2:ℝ):ℂ)
  have nz : X≠0 := by dsimp [X]; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  let w := fun ξ => portVector (C ξ) (u ξ)
  let B := fun ξ => portInsertion q (C ξ) (K ξ)
  have changeAt (ξ : Ω) : deriv (portCovariance q (C ξ) (K ξ) (u ξ)) 0 =
      X⁻¹*(-inner ℂ (w ξ) (B ξ (w ξ))) := ((inverse_variation (B ξ) (w ξ)).const_mul X⁻¹).deriv
  simp_rw [changeAt]
  rw [integral_const_mul,integral_neg]
  change ‖X*(X⁻¹*(-(∫ ξ,inner ℂ (w ξ) (B ξ (w ξ)) ∂μ)))‖^2≤_
  rw [mul_inv_cancel_left₀ nz]
  exact (dressed_ring basis w B hs hfour hring hm).2

end Law
end UV.PhotonSewing

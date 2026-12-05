import UV.ContinueCollarWeightedOperator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! The first variation and its fourth-moment bound use one and the same
geometric record in both insertions of the quadratic photon ring. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
namespace UV.PhotonSewing

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Response of the physical readout to the inverse of its normalized precision.
Here w=C^(1/2)u and B=D₀^(1/2) K D₀^(1/2) on the physical ports. -/
theorem inverse_variation (B : H →L[ℂ] H) (w : H) :
    HasDerivAt (fun z : ℂ => inner ℂ w (Ring.inverse (1+z • B) w))
      (-inner ℂ w (B w)) 0 := by
  have affine : HasDerivAt (fun z : ℂ => (1:H →L[ℂ] H)+z • B) B 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const B).const_add (1:H →L[ℂ] H)
  have h : HasFDerivAt Ring.inverse _ (1:H →L[ℂ] H) := hasFDerivAt_ringInverse (𝕜:=ℂ) (1:(H →L[ℂ] H)ˣ)
  have hinv : HasDerivAt (fun z : ℂ => Ring.inverse (1+z • B)) (-B) 0 := by
    have hzero : (1:H →L[ℂ] H)+(0:ℂ) • B=1 := by simp
    have hi : HasFDerivAt Ring.inverse _ ((1:H →L[ℂ] H)+(0:ℂ) • B) := hzero.symm ▸ h
    simpa using hi.comp_hasDerivAt (0:ℂ) affine
  let L := (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ H w)
  simpa [L] using L.hasFDerivAt.comp_hasDerivAt (0:ℂ) hinv

def hsSquare (basis : HilbertBasis ι ℂ H) (B : H →L[ℂ] H) := ∑' i,‖B (basis i)‖^2

theorem opNorm_le_hs (basis : HilbertBasis ι ℂ H) (B : H →L[ℂ] H)
    (hs : Summable (fun i => ‖B (basis i)‖^2)) : ‖B‖≤Real.sqrt (hsSquare basis B) := by
  obtain ⟨C,hC,hbound⟩ := UV.CollarEigenmode.bounded_operator_of_sq_columns basis _ hs
  have eq : C=B := by
    ext v
    have h := (basis.hasSum_repr v).mapL C
    have k := (basis.hasSum_repr v).mapL B
    simp only [map_smul,hC] at h
    simp only [map_smul] at k
    exact h.unique k
  rw [eq] at hbound
  exact (Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).mpr hbound

section Record
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem l2_pair {f g : Ω→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g)=∫ x,f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]; exact mul_comm _ _

/-- The left side is the absolute square of X times the first covariance
variation. The right side retains the full Hilbert–Schmidt ring, including
off-diagonal entries and an arbitrary Hilbert basis of the port space. -/
theorem dressed_ring (basis : HilbertBasis ι ℂ H) (w : Ω→H) (B : Ω→H →L[ℂ] H)
    (hs : ∀ᵐ ξ ∂μ,Summable fun i => ‖B ξ (basis i)‖^2)
    (hfour : MemLp (fun ξ => ‖w ξ‖^2) 2 μ)
    (hring : MemLp (fun ξ => Real.sqrt (hsSquare basis (B ξ))) 2 μ)
    (hmeas : AEStronglyMeasurable (fun ξ => inner ℂ (w ξ) (B ξ (w ξ))) μ) :
    Integrable (fun ξ => inner ℂ (w ξ) (B ξ (w ξ))) μ ∧
    ‖-(∫ ξ,inner ℂ (w ξ) (B ξ (w ξ)) ∂μ)‖^2 ≤
      (∫ ξ,‖w ξ‖^4 ∂μ)*(∫ ξ,hsSquare basis (B ξ) ∂μ) := by
  let f := fun ξ => ‖w ξ‖^2
  let g := fun ξ => Real.sqrt (hsSquare basis (B ξ))
  have hi : Integrable (fun ξ => f ξ*g ξ) μ := hfour.integrable_mul hring
  have major : ∀ᵐ ξ ∂μ, ‖inner ℂ (w ξ) (B ξ (w ξ))‖≤f ξ*g ξ := by
    filter_upwards [hs] with ξ h
    calc _ ≤ ‖w ξ‖*‖B ξ (w ξ)‖ := norm_inner_le_norm _ _
         _ ≤ ‖w ξ‖*(‖B ξ‖*‖w ξ‖) :=
           mul_le_mul_of_nonneg_left ((B ξ).le_opNorm _) (norm_nonneg _)
         _ ≤ ‖w ξ‖*(g ξ*‖w ξ‖) := by gcongr; exact opNorm_le_hs basis _ h
         _ = _ := by dsimp [f]; ring
  have normf : ‖hfour.toLp f‖^2=∫ ξ,‖w ξ‖^4 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,l2_pair hfour hfour]
    apply integral_congr_ae; exact ae_of_all _ fun _ => by ring
  have normg : ‖hring.toLp g‖^2=∫ ξ,hsSquare basis (B ξ) ∂μ := by
    rw [←real_inner_self_eq_norm_sq,l2_pair hring hring]
    exact integral_congr_ae (ae_of_all _ fun ξ => Real.mul_self_sqrt (tsum_nonneg fun _ => sq_nonneg _))
  have cs := real_inner_le_norm (hfour.toLp f) (hring.toLp g)
  rw [l2_pair hfour hring] at cs
  have bound := (norm_integral_le_of_norm_le hi major).trans cs
  refine ⟨hi.mono' hmeas major,?_⟩
  rw [norm_neg,←normf,←normg,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) bound 2
end Record
end UV.PhotonSewing

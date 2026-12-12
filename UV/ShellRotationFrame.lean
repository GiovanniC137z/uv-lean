import UV.ShellRotationContact
import UV.ShellTailTestGaussian
import UV.ContinuationSectorPlane

noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Set Metric Real Filter
open scoped Topology
variable {n : ℕ} {φ : ℝ → ℝ}

open SectorPlane
open scoped RealInnerProductSpace

/-- Shell coordinates in the orthonormal chart (eΓ, tangent, rest).
The sign is the orientation of the shell. The sector pole is unchanged. -/
def direction (n : ℕ) (i : Fin (n+2)) : UnitVector (Rest (n+2)) :=
  ⟨EuclideanSpace.single i (1:ℝ),by simp⟩

theorem orthogonal (n : ℕ) : ⟪(direction n 0).val,(direction n 1).val⟫ = 0 := by
  simp [direction,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

def rotated (n : ℕ) (z : ℝ) : UnitVector (Rest (n+2)) :=
  ⟨cos z • (direction n 0).val + sin z • (direction n 1).val,by
    have hs := norm_add_sq_real (cos z • (direction n 0).val) (sin z • (direction n 1).val)
    rw [real_inner_smul_left,real_inner_smul_right,orthogonal,norm_smul,norm_smul,
      (direction n 0).property,(direction n 1).property,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one,sq_abs,sq_abs] at hs
    nlinarith [Real.sin_sq_add_cos_sq z,norm_nonneg
      (cos z • (direction n 0).val + sin z • (direction n 1).val)]⟩

def oriented (ε : Evolution) (x : BallSpace n) (hx : x ∈ disk (n+1)) :
    UnitVector (Rest (n+2)) :=
  ⟨(split (n+1)).symm (evolutionSign ε * radius x, evolutionSign ε • x),by
    have hs := split_norm ((split (n+1)).symm (evolutionSign ε * radius x, evolutionSign ε • x))
    have hx' := mem_closedBall_zero_iff.mp hx
    have he : radius x ^ 2 = 1-‖x‖^2 := sq_sqrt (by nlinarith [norm_nonneg x])
    rw [MeasurableEquiv.apply_symm_apply] at hs
    simp only [mul_pow,evolutionSign_sq,he,norm_smul,Real.norm_eq_abs,evolutionSign_abs,one_mul] at hs
    nlinarith [norm_nonneg ((split (n+1)).symm (evolutionSign ε * radius x, evolutionSign ε • x))]⟩

theorem coordinate (ε : Evolution) {x : BallSpace n} (hx : x ∈ disk (n+1)) (z : ℝ) :
    evolutionSign ε * ⟪(rotated n (-z)).val,(oriented ε x hx).val⟫ =
      radius x*cos z - x 0*sin z := by
  have ht : split (n+1) (oriented ε x hx).val =
      (evolutionSign ε * radius x, evolutionSign ε • x) :=
    (split (n+1)).apply_symm_apply _
  have he : (oriented ε x hx).val 0 = evolutionSign ε * radius x := congrArg Prod.fst ht
  have hn : (oriented ε x hx).val 1 = evolutionSign ε * x 0 := by
    have hh := congrArg (fun p : ℝ × Rest (n+1) => p.2 0) ht
    change (oriented ε x hx).val ((0:Fin (n+2)).succAbove 0) = evolutionSign ε * x 0 at hh
    simpa using hh
  have hm (i) : ⟪(direction n i).val,(oriented ε x hx).val⟫ = (oriented ε x hx).val i := by
    simp [direction,EuclideanSpace.inner_single_left]
  simp only [rotated,inner_add_left,real_inner_smul_left,hm,he,hn,cos_neg,sin_neg]
  cases ε <;> simp [evolutionSign] <;> ring

theorem full_zero (n : ℕ) (L Q : ℝ) : full n (mark L Q) 0 = gaussian n L Q := by
  have ha : disk (n+1) =ᵐ[volume] ball (0:BallSpace n) 1 := by
    have ho : ∀ᵐ z ∂(volume : Measure (BallSpace n)), z ∉ sphere (0:BallSpace n) 1 := by
      rw [ae_iff]
      simpa only [not_not,Set.setOf_mem_eq] using
        Measure.addHaar_sphere_of_ne_zero volume (0:BallSpace n) one_ne_zero
    filter_upwards [ho] with x hx
    exact propext ⟨fun h => mem_ball_zero_iff.mpr (lt_of_le_of_ne
      (mem_closedBall_zero_iff.mp h) (fun he => hx (mem_sphere_zero_iff_norm.mpr he))),
      fun h => ball_subset_closedBall h⟩
  rw [full,setIntegral_congr_set ha,measureReal_def,measure_congr ha,← average_eq]
  simp [average,probe,radius,mark,measureReal_def]

theorem full_gaussian_limit (n : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun Q => deriv (deriv (full n (mark L Q))) 0) atTop (𝓝 1) := by
  have h (Q : ℝ) := full_contact n (show Continuous (mark L Q) by unfold mark; fun_prop)
  simp_rw [h,full_zero]
  simpa [mark] using (tendsto_const_nhds (x:=(1:ℝ))).sub (gaussian_limit n hL)

end UV.ShellTailTest

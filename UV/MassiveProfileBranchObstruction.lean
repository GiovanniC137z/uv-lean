import UV.GeneralStableBranchObstruction
import UV.PrincipalSqrt

/-! The literal normalized massive profile's branch at `z = -μ²`.
The obstruction excludes every meromorphic germ agreeing with the actual
real profile from the right, independently of the values chosen on a cut. -/

noncomputable section
open Filter Set
open scoped Topology

namespace UV

def massiveProfileContinuation (μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((μ : ℂ) - principalSqrt (z + ((μ ^ 2 : ℝ) : ℂ)))

theorem massiveProfileContinuation_ofReal (μ : ℝ) {u : ℝ}
    (hu : 0 ≤ u + μ ^ 2) :
    massiveProfileContinuation μ (u : ℂ) = (kernel 1 μ u : ℂ) := by
  rw [massiveProfileContinuation, ← Complex.ofReal_add, principalSqrt_ofReal hu]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_exp]
  congr 1
  unfold kernel depthProfile
  congr 1
  ring

theorem massiveProfileContinuation_normalized {μ : ℝ} (hμ : 0 ≤ μ) :
    massiveProfileContinuation μ 0 = 1 := by
  rw [massiveProfileContinuation, zero_add, principalSqrt_ofReal (sq_nonneg μ), Real.sqrt_sq hμ]
  simp

theorem massiveProfileContinuation_differentiableOn (μ : ℝ) :
    DifferentiableOn ℂ (massiveProfileContinuation μ)
      {z : ℂ | z + ((μ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane} := by
  intro z hz
  have hs := (principalSqrt_hasDerivAt hz).comp z
    ((hasDerivAt_id z).add_const ((μ ^ 2 : ℝ) : ℂ))
  exact (hs.const_sub (μ : ℂ)).cexp.differentiableAt.differentiableWithinAt

/-- This is a germ obstruction for the actual real kernel, even if the
putative meromorphic continuation is required to agree only above `-μ²`. -/
theorem massive_profile_no_meromorphic_extension (μ : ℝ) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (-((μ ^ 2 : ℝ) : ℂ)) ∧
      (∀ᶠ u : ℝ in 𝓝[>] (-(μ ^ 2)), F (u : ℂ) = (kernel 1 μ u : ℂ)) := by
  rintro ⟨F, hF, he⟩
  let A : ℂ → ℂ := fun z => z - ((μ ^ 2 : ℝ) : ℂ)
  have hA : AnalyticAt ℂ A 0 := by dsimp [A]; fun_prop
  have hF' : MeromorphicAt (F ∘ A) 0 :=
    (show MeromorphicAt F (A 0) by simpa only [A, zero_sub] using hF).comp_analyticAt hA
  let G : ℂ → ℂ := fun z => Complex.exp (-(μ : ℂ)) * F (A z)
  have hG : MeromorphicAt G 0 :=
    (MeromorphicAt.const (Complex.exp (-(μ : ℂ))) 0).fun_mul hF'
  have hpath : Tendsto (fun x : ℝ => x - μ ^ 2) (𝓝[>] 0) (𝓝[>] (-(μ ^ 2))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun x : ℝ => x - μ ^ 2) := continuous_id.sub continuous_const
      simpa only [zero_sub] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      change -(μ ^ 2) < x - μ ^ 2
      linarith
  apply stretched_exponential_no_meromorphic_extension
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨G, hG, ?_⟩
  filter_upwards [hpath.eventually he] with x hx
  have hAx : A (x : ℂ) = ((x - μ ^ 2 : ℝ) : ℂ) := by simp [A]
  have hk : kernel 1 μ (x - μ ^ 2) = Real.exp (μ - Real.sqrt x) := by
    unfold kernel depthProfile
    rw [sub_add_cancel]
    congr 1
    ring
  dsimp only [G]
  rw [hAx, hx, hk]
  calc
    _ = (Real.exp (-Real.sqrt x) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by rw [Real.sqrt_eq_rpow]

theorem massiveProfileContinuation_not_meromorphic (μ : ℝ) :
    ¬ MeromorphicAt (massiveProfileContinuation μ) (-((μ ^ 2 : ℝ) : ℂ)) := by
  intro hm
  apply massive_profile_no_meromorphic_extension μ
  refine ⟨massiveProfileContinuation μ, hm, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  change -(μ ^ 2) < u at hu
  exact massiveProfileContinuation_ofReal μ (by linarith : 0 ≤ u + μ ^ 2)

theorem massiveProfileContinuation_not_analytic (μ : ℝ) :
    ¬ AnalyticAt ℂ (massiveProfileContinuation μ) (-((μ ^ 2 : ℝ) : ℂ)) := by
  intro ha
  exact massiveProfileContinuation_not_meromorphic μ ha.meromorphicAt

end UV

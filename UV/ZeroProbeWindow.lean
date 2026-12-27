import UV.ZeroSignedField

/-! The external Fourier probes use the original undamped boundary
modes. Every finitely supported readout is eventually retained,
and the single-mode Schwartz tests have exactly that support. -/

noncomputable section
open MeasureTheory Filter UV.NextCurvatureLaw UV.SectorPlane UV.ContinueCurvatureGaussian
open UV.ContinueCurvatureModes UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
open UV.ResumeCurvatureRawIdentity
namespace UV.HeatLinkMaxwell

variable (φ : Fin 4 → SchwartzTest) (S : Finset MeanZeroMode)

def FiniteTest : Prop :=
  ∃ P : Finset MeanZeroMode, ∀ k ∉ P, ∀ i, modeTestPair k (φ i) = 0

theorem individual_tests (p : Fin 4 → MeanZeroMode) :
    FiniteTest (fun i => fourierSchwartzTest (p i)) := by
  refine ⟨Finset.univ.image p,fun k hk i => ?_⟩
  rw [modeTestPair_fourierSchwartzTest,if_neg]
  rintro rfl
  exact hk (Finset.mem_image_of_mem p (Finset.mem_univ i))

def boundaryRead (X : Sample) : ℂ :=
  ∑ j : ↥(symmetricModes S), ∑ i : Fin 4,
    (modeTestPair j.val (φ i):ℂ) * (rawCoefficient j.val (osAxis i) (sample X):ℂ)

theorem boundary_value (X : Sample) :
    boundaryRead φ S X =
      (finiteLinear ((symmetricModes S).product Finset.univ) (probeWeight φ) (sample X):ℂ) := by
  rw [probe_cutoff]
  simp only [boundaryRead,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Finset.sum_coe_sort _ (fun j => ∑ i : Fin 4,
    (modeTestPair j (φ i):ℂ) * (rawCoefficient j (osAxis i) (sample X):ℂ))

theorem boundary_eventual (h : FiniteTest φ) :
    ∀ᶠ R : Finset MeanZeroMode in atTop, ∀ X, boundaryRead φ R X = (photonProbe φ X:ℂ) := by
  obtain ⟨P,hP⟩ := h
  filter_upwards [eventually_ge_atTop P] with R hR
  intro X
  rw [boundary_value,photonProbe,tsum_eq_sum (s:=(symmetricModes R).product Finset.univ)]
  · rfl
  · intro j hj
    have hn : j.1 ∉ P := by
      intro hjP
      exact hj (Finset.mem_product.mpr
        ⟨Finset.mem_union_left _ (hR hjP),Finset.mem_univ _⟩)
    simp [probeWeight,hP _ hn]

theorem raw_expansion (j : ↥(symmetricModes S)) (i : Fin 4) :
    Expansion (coordinate S) (fun X => (rawCoefficient j.val (osAxis i) (sample X):ℂ)) := by
  refine expansion_eq (expansion_add
    (expansion_mul (expansion_constant _ (quadrature j.val false))
      (expansion_slot (coordinate S) (i,j)))
    (expansion_mul (expansion_constant _ (quadrature j.val true))
      (expansion_slot (coordinate S) (i,reversal S j)))) ?_
  intro X hx
  rw [show sample X = X from if_pos hx]
  exact raw_signal _ _ _

theorem boundary_expansion : Expansion (coordinate S) (boundaryRead φ S) := by
  unfold boundaryRead
  apply expansion_sum
  intro j _
  apply expansion_sum
  intro i _
  exact expansion_mul (expansion_constant _ _) (raw_expansion S j i)

end UV.HeatLinkMaxwell
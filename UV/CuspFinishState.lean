import UV.CuspFinishDepth
import Mathlib.Analysis.Complex.Order

/-! A positive, normalized state on bounded observables of the common
occupation space, obtained by integrating the same Gibbs ensemble. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane Filter
open scoped ComplexInnerProductSpace ComplexOrder

def gibbsMass (β : ℝ) (c : SpectrumCode) (j : ℕ) := exp (-β*level c j)/codeTrace β c

def diagonalEntry (d m β : ℝ) (c : SpectrumCode) (A : EndOp) (j : ℕ) : ℂ :=
  (gibbsMass β c j:ℂ) * ⟪state d m c j,A (state d m c j)⟫

def expectation (d m β : ℝ) (c : SpectrumCode) (A : EndOp) : ℂ :=
  ∑' j,diagonalEntry d m β c A j

/-- A bounded state of the mixed ensemble with its exact Gibbs formula. -/
def GibbsState (d m β : ℝ) (ν : Measure ℝ) (f : ℝ → SpectrumCode) : Prop :=
  ∃ Φ : EndOp →L[ℂ] ℂ, Φ 1=1 ∧ (∀ A : EndOp, 0≤Φ (star A*A)) ∧
    ∀ A : EndOp, Integrable (fun r => expectation d m β (f r) A) ν ∧
      Φ A = ∫ r, expectation d m β (f r) A ∂ν

structure NormalizedCode (d m β : ℝ) (c : SpectrumCode) : Prop where
  unit : ∀ j, ‖state d m c j‖=1
  nonneg : ∀ j, 0≤gibbsMass β c j
  mass : HasSum (gibbsMass β c) 1

theorem code_normalized {L κ m β D g : ℝ} {hL : 0<L} {hκ : 0<κ} {r : Depth} {c : SpectrumCode}
    (hm : 0<m) (hβ : 0<β) (form : SharpComparison hL hκ m D)
    (hc : validSpectrum hL hκ m g r c) : NormalizedCode (lattice hL) m β c := by
  obtain ⟨b,hb⟩ := hc.1
  obtain ⟨sm,he,hz,_⟩ := code_trace hm hβ form hc
  refine ⟨fun j => by rw [hb,b.orthonormal.norm_eq_one],fun _ => (div_pos (exp_pos _) hz).le,?_⟩
  have hs := sm.hasSum.div_const (codeTrace β c)
  rw [←he,div_self hz.ne'] at hs
  exact hs

section Expectation
variable {d m β : ℝ} {c : SpectrumCode} (hc : NormalizedCode d m β c)
include hc

private theorem observation_bound (A : EndOp) :
    Summable (diagonalEntry d m β c A) ∧ ‖expectation d m β c A‖ ≤ ‖A‖ := by
  have b (j) : ‖diagonalEntry d m β c A j‖ ≤ gibbsMass β c j * ‖A‖ := by
    unfold diagonalEntry
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc.nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (hc.nonneg j)
    apply (norm_inner_le_norm ..).trans
    rw [hc.unit,one_mul]
    exact (A.le_opNorm _).trans_eq (by rw [hc.unit,mul_one])
  have g := hc.mass.mul_right ‖A‖
  have s := g.summable.of_norm_bounded b
  exact ⟨s,(norm_tsum_le_tsum_norm s.norm).trans <|
    (s.norm.tsum_le_tsum b g.summable).trans_eq (g.tsum_eq.trans (one_mul _))⟩

private theorem observation_one : expectation d m β c 1 = 1 := by
  have h (j) : diagonalEntry d m β c 1 j = (gibbsMass β c j:ℂ) := by
    simp [diagonalEntry,inner_self_eq_norm_sq_to_K,hc.unit]
  simp only [expectation,h,←Complex.ofReal_tsum,hc.mass.tsum_eq,Complex.ofReal_one]

private theorem observation_positive (A : EndOp) : 0≤expectation d m β c (star A*A) := by
  apply tsum_nonneg
  intro j
  let u := state d m c j
  change 0 ≤ (gibbsMass β c j:ℂ)*⟪u,A.adjoint (A u)⟫
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change 0 ≤ (gibbsMass β c j:ℂ)*(‖A u‖:ℂ)^2
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg (hc.nonneg j) (sq_nonneg _))

private theorem observation_add (A B : EndOp) :
    expectation d m β c (A+B) = expectation d m β c A + expectation d m β c B := by
  unfold expectation
  rw [←(observation_bound hc A).1.tsum_add (observation_bound hc B).1]
  exact tsum_congr fun j => by simp only [diagonalEntry,ContinuousLinearMap.add_apply,
    inner_add_right,mul_add]

end Expectation

private theorem observation_scale (d m β : ℝ) (c : SpectrumCode) (z : ℂ) (A : EndOp) :
    expectation d m β c (z • A) = z • expectation d m β c A := by
  unfold expectation
  rw [smul_eq_mul,←tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [diagonalEntry,ContinuousLinearMap.smul_apply,inner_smul_right]
  exact mul_left_comm ..

theorem mixed_gibbs_state [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation]
    {d m β : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → SpectrumCode) (hf : AEMeasurable f ν) (hn : ∀ᵐ r ∂ν, NormalizedCode d m β (f r)) :
    GibbsState d m β ν f := by
  letI := occupation_separable
  let G (A : EndOp) (r) := expectation d m β (f r) A
  have b (A) : ∀ᵐ r ∂ν, ‖G A r‖ ≤ ‖A‖ := hn.mono (fun _ hr => (observation_bound hr A).2)
  have hi (A) : Integrable (G A) ν := by
    apply (integrable_const (μ:=ν) ‖A‖).mono' _ (b A)
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
      (f:=fun s r => ∑ j∈s,diagonalEntry d m β (f r) A j)
    · intro t
      refine Finset.aestronglyMeasurable_fun_sum t fun j _ => ?_
      have he : Measurable (fun c => level c j) := (measurable_pi_apply j).snd
      have hp : Measurable (fun c => (gibbsMass β c j:ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((Real.measurable_exp.comp (measurable_const.mul he)).div (measurable_code_trace β))
      have hu : Continuous (fun c => state d m c j) :=
        (liftVector d m).continuous.comp (continuous_apply j).fst
      exact ((hp.mul (hu.inner (A.continuous.comp hu)).measurable).comp_aemeasurable hf).aestronglyMeasurable
    · exact hn.mono fun _ hr => (observation_bound hr A).1.hasSum
  let T : EndOp →ₗ[ℂ] ℂ := {
    toFun := fun A => ∫ r,G A r ∂ν
    map_add' := by
      intro A B
      rw [←integral_add (hi A) (hi B)]
      exact integral_congr_ae (hn.mono fun _ hr => observation_add hr A B)
    map_smul' := by
      intro z A
      change (∫ r,G (z • A) r ∂ν) = z • ∫ r,G A r ∂ν
      rw [←integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun r => observation_scale d m β (f r) z A
  }
  have norm (A) : ‖T A‖≤1*‖A‖ := by
    simpa using norm_integral_le_of_norm_le_const (b A)
  refine ⟨T.mkContinuous 1 norm,?_,?_,fun A => ⟨hi A,rfl⟩⟩
  · change (∫ r,G 1 r ∂ν)=1
    rw [integral_congr_ae (show G 1=ᵐ[ν] fun _ => 1 from hn.mono fun _ hr => observation_one hr)]
    simp
  · intro A
    exact integral_nonneg_of_ae (f:=G (star A*A)) (hn.mono fun _ hr => observation_positive hr A)

end UV.ThermalPair.Smeared.Interaction.Cube

import UV.WilsonPhotonBoundaryIntegral
import UV.WilsonPhotonBoundaryRegression

/-! Square-integrable boundary photon insertions under the common
positive return and the same Gaussian process as the charged source. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset Set Real Filter
open scoped Topology ENNReal

variable {ι : Type} [Fintype ι]
def boundaryReadout (L : VisitDepth) (q : ℝ) (v : PhotonHilbert) (a b : PhotonSample) :=
  boundaryRegression L q*a v+boundaryComplement L q*b v

def boundaryWord (q : ι→ℝ) (v : ι→PhotonHilbert) (p : PreparedSample × PhotonSample) :=
  ∏ i,boundaryReadout p.1.1.1 (q i) (v i) p.1.2 p.2

private theorem probe_moment {ν : Measure PhotonSample} {Z} (field : IsIntervalField ν Z) (v : PhotonHilbert) (n : ℕ) :
    MemLp (fun z => z v) (n:ℝ≥0∞) ν := by
  have m : Measurable (fun z : PhotonSample => z v) := measurable_pi_apply _
  by_cases hn : n=0
  · subst n; simpa using m.aestronglyMeasurable
  apply (integrable_norm_rpow_iff m.aestronglyMeasurable (by exact_mod_cast hn) (by simp)).mp
  simp only [ENNReal.toReal_natCast,rpow_natCast,Real.norm_eq_abs,←abs_pow]
  have I := (osPositiveProcess_wick (formCovariance PhotonHilbert) ν field.1).integrable (List.replicate n v)
  simpa [osMonomial,List.map_replicate] using I.abs

/-- One independent copy supplies the conditional boundary fluctuation.
Averaging it produces a square-integrable insertion for the original
charged source even for repeated or coincident fixed probes. -/
theorem boundary_word_moments {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z} (field : IsIntervalField ν Z)
    (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ] (q : ι→ℝ) (hq : ∀ i,0<q i) (v : ι→PhotonHilbert) :
    let μ := ρ.prod ν
    MemLp (boundaryWord q v) 2 (μ.prod ν) ∧
    MemLp (fun y : PreparedSample => (∫ z,boundaryWord q v (y,z) ∂ν : ℝ)) 2 μ := by
  intro μ
  let Ω := PreparedSample × PhotonSample
  let jointLaw := μ.prod ν
  let S (p : Ω) := ∑ i, (|p.1.2 (v i)|+|p.2 (v i)|)
  have sp (p) : 0≤S p := sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ms (n : ℕ) : MemLp S (n:ℝ≥0∞) jointLaw := by
    apply memLp_finset_sum
    intro i _
    have c := (probe_moment field (v i) n).norm
    exact (c.comp_measurePreserving (measurePreserving_snd.comp measurePreserving_fst)).add
        (c.comp_measurePreserving measurePreserving_snd)
  have word_m : Measurable (boundaryWord q v) := by
    apply Finset.measurable_prod
    intro i _
    obtain ⟨r,b⟩ := boundary_regression_measurable (hq i)
    exact ((r.comp measurable_fst.fst.fst).mul ((measurable_pi_apply _).comp measurable_fst.snd)).add
      ((b.comp measurable_fst.fst.fst).mul ((measurable_pi_apply _).comp measurable_snd))
  have word_bound (p : Ω) : |boundaryWord q v p|≤S p^Fintype.card ι := by
    rw [boundaryWord,Finset.abs_prod,←card_univ,←prod_const]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    obtain ⟨r0,r1,b0,b1,_⟩ := boundary_regression_law p.1.1.1 (hq i)
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg r0,abs_of_nonneg b0]
    exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) r1) (mul_le_of_le_one_left (abs_nonneg _) b1)).trans
      (single_le_sum (f:=fun i => |p.1.2 (v i)|+|p.2 (v i)|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ i))
  let n := Fintype.card ι
  have Isq : Integrable (fun p => S p^(n*2)) jointLaw := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sp _)] using (ms (n*2)).integrable_norm_pow'
  have powI : Integrable (fun p => (boundaryWord q v p)^2) jointLaw := Isq.mono' (word_m.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => by simpa only [Real.norm_eq_abs,abs_pow,←pow_mul] using pow_le_pow_left₀ (abs_nonneg _) (word_bound p) 2)
  have iw := (memLp_two_iff_integrable_sq word_m.aestronglyMeasurable).mpr powI
  exact ⟨iw,marginal_mem_two iw⟩

end UV.WilsonCharge

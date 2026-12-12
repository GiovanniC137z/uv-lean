import UV.LockedKernelComparison
/-! A single convention for the positive exponential-moment domains
of all five rows of the kernel table. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace UV.SectorPlane
def positiveDomain (ρ : Measure ℝ) : Set ℝ :=
  {ε | 0 < ε ∧ (∫⁻ τ, ENNReal.ofReal (exp (ε*τ)) ∂ρ) < ∞}

theorem positive_domain_iff (ρ : Measure ℝ) (ε : ℝ) :
    ε ∈ positiveDomain ρ ↔ 0 < ε ∧ Integrable (fun τ => exp (ε*τ)) ρ := by
  simp only [positiveDomain,mem_setOf_eq,Integrable,
    hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun τ => exp_nonneg (ε*τ)),
    and_iff_right (by fun_prop : AEStronglyMeasurable (fun τ => exp (ε*τ)) ρ)]

theorem stable_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (diamond : Plane E) {r : ℝ} (hr : 0<r) (h1 : r<1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iic 0) = 0 ∧
      (∀ a q, laplace ρ (diamond.heatArgument a q) =
        exp (-((a^2*(q.1^2+‖q.2‖^2))^r))) ∧
      (∀ β : ℝ, 0<β → inverseMoment ρ β = ENNReal.ofReal (Gamma (β/r)/(r*Gamma β)) ∧
        inverseMoment ρ β < ∞) ∧
      (∀ δ : ℝ, 0<δ → 0 < ρ (Ioo 0 δ)) ∧
      (∀ p : ℝ, 0<p → (stablePositiveMoment ρ p < ∞ ↔ p<r)) ∧ positiveDomain ρ = ∅ := by
  obtain ⟨ρ,hp,hn,hz,ht,hm,hg,hs,he⟩ := general_stable_law_source_conclusions hr h1
  letI := hp
  refine ⟨ρ,hp,?_,?_,hm,hg,hs,?_⟩
  · rw [←Iio_union_right]
    exact measure_union_null hn hz
  · intro a q
    rw [stretched_laplace_nonnegative_argument ρ hr hn ht (diamond.heat_argument a q).2,
      (diamond.heat_argument a q).1]
  · apply eq_empty_of_forall_notMem
    rintro ε ⟨hε,hfin⟩
    exact hfin.ne (he ε hε)

theorem domain_table {τ b ν μ r : ℝ} (hb : 0<b) (hν : 0<ν) (hr : 0<r) (h1 : r<1)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hn : ρ (Iio 0) = 0)
    (ht : ∀ u : ℝ, 0<u → laplace ρ u = exp (-(u^r))) :
    positiveDomain (Measure.dirac τ) = Ioi 0 ∧
    positiveDomain (powerKernelMeasure b ν) = Ioo 0 b ∧
    positiveDomain ρ = ∅ ∧
    positiveDomain (oqedMeasure μ) = Ioc 0 (μ^2) ∧
    positiveDomain gappedGeometricMeasure = Ioo 0 (log 2) := by
  refine ⟨?_,?_,?_,?_,gappedGeometric_exponential_moment_domain⟩
  · ext ε
    simp [positiveDomain]
  · ext ε
    rw [positive_domain_iff,powerKernel_exponential_integrable_iff hb hν]
    rfl
  · apply eq_empty_of_forall_notMem
    rintro ε ⟨hε,hfin⟩
    exact hfin.ne (stretched_laplace_exponential_infinite ρ hr h1 hε hn ht)
  · ext ε
    simp [positiveDomain,oqedExponentialMoment_finite_iff]
end UV.SectorPlane

import UV.MovingContribution

/-! Finite dyadic reference mass, infinite total free mass. One reference law works simultaneously for every fixed basis, mass, coupling and exponent at least one half. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


def radius (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem reference_finite : Summable radius :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem shrink : Tendsto radius atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨reference_finite.tendsto_atTop_zero,
    .of_forall fun n => (show 0<radius n by unfold radius;positivity)⟩

theorem blow_up {t : ℕ → ℝ} {p : ℕ → ℝ → ℝ} (ht : Tendsto t atTop (𝓝[>] (0:ℝ)))
    (hc : 0<C) (he : ∀ n,Estimate q C (t n) (metric u χ (t n)) (p n))
    (hm : 0<m) (hk : 0<κ) (ha : 1/2≤α) (B : NormalReciprocalBasis) :
    (∑' n,contribution B m κ α (t n) (metric u χ (t n)) (p n)) = ∞ := by
  have ht' : Tendsto (fun n => 120*C*t n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_iff.mp ht).1.const_mul (120*C)
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with n (hn : 0<t n)
      using mul_pos (by positivity) hn
  have hb := ENNReal.tendsto_ofReal_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht')
  apply top_unique
  apply le_of_tendsto hb
  filter_upwards [ht.eventually (beats B hm hk ha C),
    ht.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))] with n hz hn
  simp only [Function.comp_apply,←one_div]
  exact (contribution_lower (he n) hn.1 (by linarith [hn.2]) hc hz).trans (ENNReal.le_tsum n)

theorem sharpness (D : Switch d u χ) (hq : 0<q) :
    ∃ N : ℕ,∃ p : ℕ → ℝ → ℝ, let t := fun n => radius (n+N)
      Summable t ∧ (∀ n,GroundLaw (metric u χ (t n)) q (p n)) ∧
      ∀ (B : NormalReciprocalBasis) (m κ α : ℝ),0<m → 0<κ → 1/2≤α →
        (∑' n,contribution B m κ α (t n) (metric u χ (t n)) (p n)) = ∞ := by
  obtain ⟨C,hc,H⟩ := uniform_family D hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (shrink.eventually H)
  choose p hp using fun n => hN (n+N) (by omega)
  refine ⟨N,p,?_,fun n => (hp n).1,?_⟩
  · exact (summable_nat_add_iff N).mpr reference_finite
  intro B m κ α hm hk ha
  exact blow_up (shrink.comp (tendsto_add_atTop_nat N)) hc hp hm hk ha B

end UV.MovingCollar

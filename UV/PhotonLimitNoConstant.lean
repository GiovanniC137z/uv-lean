import UV.PhotonLimitAtom
import UV.PhotonLimitResolvent

/-! A constant component is excluded by the upper Maxwell bound at any nonzero momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
namespace Mode
variable {F:ℝ→ℝ} {k δ:ℝ} (h:Mode F k δ) (μ:Measure ℝ) [IsFiniteMeasure μ]
  (s:∀ᵐ E ∂μ,0≤E) (e:∀ t,0≤t→lap μ t=F t)
include h s e

theorem no_atom:μ {0}=0:=by
  have b:Tendsto (fun n=>gap n*((1-δ)⁻¹*(value 0 (k+gap n)/(2*k)))) atTop (𝓝 0):=by
    have :=h.pos
    simp_rw [fun n=>inv_value (add_pos h.pos (gap_pos n))]
    simpa using gaps.mul ((((gaps.const_add k).inv₀ (by linarith)).div_const (2*k)).const_mul (1-δ)⁻¹)
  have w:=le_of_tendsto_of_tendsto (atom μ s) b
    (Eventually.of_forall fun n=>mul_le_mul_of_nonneg_left
      (filtered h μ s e (gap_pos n) 0).2 (gap_pos n).le)
  exact (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm w ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top _ _)

theorem positive_energy:∀ᵐ E ∂μ,0<E:=by
  have u:∀ᵐ E ∂μ,E≠0:=by simpa [ae_iff] using no_atom h μ s e
  filter_upwards [s,u] with E l v
  exact lt_of_le_of_ne l (Ne.symm v)
end Mode

end Spectral
end UV.PhotonLimit

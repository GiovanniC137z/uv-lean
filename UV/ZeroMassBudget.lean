import UV.ZeroMassBessel
import UV.InvariantMassSpectator

/-! Uniform recoil cost for every finite orthonormal family and every spectator momentum. The unweighted trace estimate is proved on the full interacting space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UV.SectorPlane Real
variable {m m₃ g : ℝ} (hm : 0<m) (hs : 0<m₃) (D : Massive E (4*m^2))
  (χ : E) (hg : 0≤g) (hχ : ‖χ‖=1) (q : Spatial)

include hm hs hχ

theorem Massive.cluster_cost :
    ‖(2*√(m₃^2+‖q‖^2)) • D.recoil χ hg (‖q‖^2)‖ ≤ g*(1+m₃/(2*m)) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (D.recoil_bound χ hg hχ (sq_nonneg _))
    (by positivity)).trans (InvariantMass.spectator_recoil_uniform hm hs hg q)

theorem Massive.cluster_trace {ι : Type*} {b : ι → E} (hb : Orthonormal ℂ b) (s : Finset ι) :
    (∑ i ∈ s,(⟪b i,(2*√(m₃^2+‖q‖^2)) • D.recoil χ hg (‖q‖^2) (b i)⟫_ℂ).re)
      ≤ g*(1+m₃/(2*m)) := by
  simp_rw [←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (D.trace_bound χ hg hχ (sq_nonneg _) hb s)
    (by positivity)).trans (InvariantMass.spectator_recoil_uniform hm hs hg q)

end UV.MassShell
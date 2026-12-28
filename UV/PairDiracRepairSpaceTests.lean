import UV.PairDiracRepairEnds
import UV.PairDiracRepairWick
import UV.PairDiracRepairParseval
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier tests come from genuine fields. Any L² charged endpoint and any continuous slab path of spatial L² photon tests are allowed. These include smooth tests on the compact slab and rectangular spatial torus after taking unit-period coordinates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Space := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))
def basis (j : Site) : Space := UnitAddTorus.mFourierBasis j

theorem basis_orthogonal : Orthonormal ℂ basis := UnitAddTorus.mFourierBasis.orthonormal

def sampled (f : Space) : Test where
  val j := inner ℂ (basis j) f
  square := basis_orthogonal.inner_products_summable f

theorem sampled_value (f : Space) (j : Site) :
    (sampled f).val j = UnitAddTorus.mFourierCoeff f j := by
  rw [←UnitAddTorus.mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  rfl

theorem sampled_cost (f : Space) : (sampled f).cost ≤ ‖f‖^2 :=
  basis_orthogonal.tsum_inner_products_le f

variable {f : ℝ → Space} {T : ℝ}
def history (f : ℝ → Space) (j : Site) (t : ℝ) := inner ℂ (basis j) (f t)

theorem history_cont (hf : Continuous f) (j : Site) :
    Continuous (history f j) := continuous_const.inner hf

theorem history_sum (hf : Continuous f) (T : ℝ) :
    Summable (fun j => ∫ t,‖history f j t‖^2 ∂spanTime T) := by
  have hi (j : Site) : Integrable (fun t => ‖history f j t‖^2) (spanTime T) :=
    ((history_cont hf j).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk : Integrable (fun t => ‖f t‖^2) (spanTime T) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb (s : Finset Site) : (∑ j ∈ s,∫ t,‖history f j t‖^2 ∂spanTime T) ≤
      ∫ t,‖f t‖^2 ∂spanTime T := by
    rw [←integral_finset_sum s (fun j _ => hi j)]
    exact integral_mono (integrable_finset_sum _ fun j _ => hi j) hk
      (fun t => basis_orthogonal.sum_inner_products_le (f t))
  exact summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _) hb

theorem bounded_history (hf : Continuous f) (T : ℝ) (j : Site) :
    ∃ C : ℝ, 0≤C ∧ ∀ t ∈ Icc 0 T, ‖history f j t‖ ≤ C := by
  obtain ⟨B,h⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn
    (history_cont hf j).continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun t ht => (h t ht).trans (le_max_right _ _)⟩

end UV.FixedShell

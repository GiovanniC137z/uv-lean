import UV.ZeroCellChart

/-! Completeness of the cell characters in physical volume, by pulling
the compact character algebra through the actual cell chart. -/

noncomputable section
open MeasureTheory Set Real Submodule UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential
open scoped ENNReal ComplexInnerProductSpace
namespace UV.CellSpectrum

open private wilson_span_dense from UV.ContinueWilsonTorusBasis
local instance cellPeriod : Fact (0 < (2:ℝ)*Real.pi) := ⟨by positivity⟩

variable (D : ChordFrame)

def rawWave (k : TorusMode) := ContinuousMap.toLp 2 (cellLaw D) ℂ (torusCharacter k)
def incoming (k : TorusMode) := cellMode D.basis (D.mom k)

theorem wave_read (k : TorusMode) :
    pullL2 D (rawWave D k) = ((sqrt (cellSize D.basis) : ℝ) : ℂ) • incoming D k := by
  apply Lp.ext
  have hc := (chart_measure D).quasiMeasurePreserving.ae
    ((torusCharacter k).coeFn_toLp (p:=2) (𝕜:=ℂ) (cellLaw D))
  filter_upwards [Lp.coeFn_compMeasurePreserving (rawWave D k) (chart_measure D),
    hc, Lp.coeFn_smul ((sqrt (cellSize D.basis) : ℝ) : ℂ) (incoming D k),
    cellMode_coe D.basis (D.mom k)] with x hx hw hs hm
  change Lp.compMeasurePreserving _ (chart_measure D) (rawWave D k) x = _
  rw [hx,hs,Function.comp_apply,rawWave,hw,slice_character,Pi.smul_apply,incoming,hm,
    normalizedWave,smul_eq_mul,Complex.ofReal_inv]
  exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
    (sqrt_pos.mpr (cellSize_pos D.basis)).ne') _).symm

theorem raw_dense : (span ℂ (range (rawWave D))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span,ContinuousLinearMap.coe_coe,
    ← Set.range_comp, Function.comp_def,rawWave] using
    (ContinuousMap.toLp_denseRange ℂ (cellLaw D) ℂ (p:=(2:ENNReal))
      (by norm_num)).topologicalClosure_map_submodule wilson_span_dense

theorem cell_dense : (span ℂ (range (incoming D))).topologicalClosure = ⊤ := by
  let L := (pullL2 D).toContinuousLinearMap
  have hd : DenseRange L := (show Function.Surjective L from pull_surjective D).denseRange
  have he := hd.topologicalClosure_map_submodule (raw_dense D)
  rw [Submodule.map_span] at he
  have hs : span ℂ (L '' range (rawWave D)) ≤ span ℂ (range (incoming D)) := by
    apply span_le.mpr
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    change pullL2 D (rawWave D k) ∈ _
    rw [wave_read]
    exact smul_mem _ _ (subset_span (mem_range_self k))
  exact top_unique (he.ge.trans (Submodule.topologicalClosure_mono hs))

def cellBasis : HilbertBasis TorusMode ℂ (Cell D) :=
  HilbertBasis.mk (relative_chord_box_orthonormal D) (cell_dense D).ge

theorem basis_vector (k : TorusMode) : cellBasis D k = incoming D k :=
  congrFun (HilbertBasis.coe_mk (relative_chord_box_orthonormal D) (cell_dense D).ge) k

end UV.CellSpectrum

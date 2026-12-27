import UV.RelativeChordFourierCell
import UV.ContinueWilsonTorusBasis
import UV.ResumeCurvatureSmooth
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! The normalized Fourier modes on a general flat period cell.
The adjoint of the reciprocal map gives a one-to-one torus chart
on the half-open cell. No orthogonality of the periods is required. -/

noncomputable section
open MeasureTheory Set Real UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open scoped RealInnerProductSpace ENNReal
namespace UV.CellSpectrum

local instance cellPeriod : Fact (0 < (2:ℝ)*Real.pi) := ⟨by positivity⟩

variable (D : ChordFrame)

def angles (x : OSFourSpace) := D.map.adjoint x

def torusMap (x : OSFourSpace) : Torus := coverPoint (angles D x)

theorem angle_formula (x : OSFourSpace) (i : Fin 4) :
    angles D x i = D.basis.repr x i * (2 * π) := by
  have h : angles D x i = ⟪x,D.map (EuclideanSpace.single i 1)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]
    simp [angles]
  rw [h]
  conv_lhs => rw [← D.basis.sum_repr x]
  rw [sum_inner]
  simp_rw [real_inner_smul_left, D.pair]
  simp [EuclideanSpace.single_apply]

theorem cell_range {x : OSFourSpace} (h : x ∈ ZSpan.fundamentalDomain D.basis) (i : Fin 4) :
    angles D x i ∈ Ico 0 (0 + 2 * π) := by
  rw [angle_formula,zero_add]
  have hi : D.basis.repr x i ∈ Ico (0 : ℝ) 1 := h i
  exact ⟨mul_nonneg hi.1 (by positivity),mul_lt_of_lt_one_left (by positivity) hi.2⟩

theorem cell_injective : InjOn (torusMap D) (ZSpan.fundamentalDomain D.basis) := by
  intro x hx y hy h
  apply D.basis.repr.injective
  ext i
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (cell_range D hx i) (cell_range D hy i)).mp (congrFun h i)
  rw [angle_formula, angle_formula] at he
  exact mul_right_cancel₀ (by positivity : 2 * π ≠ 0) he

theorem chart_continuous : Continuous (torusMap D) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (2 * π)).comp
    ((EuclideanSpace.proj i).continuous.comp D.map.adjoint.continuous)

theorem slice_character (k : TorusMode) (x : OSFourSpace) :
    torusCharacter k (torusMap D x) = phase (D.mom k) x := by
  rw [torusMap, character_cover_eq_exp, phase]
  have he : phaseLinear k (angles D x) = ⟪x,D.mom k⟫ := by
    change ⟪phaseVector k, D.map.adjoint x⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    rfl
  rw [he]

def cellLaw := (cellVolume D.basis).map (torusMap D)

instance cellLawFinite : IsFiniteMeasure (cellLaw D) := by unfold cellLaw; infer_instance

theorem chart_measure : MeasurePreserving (torusMap D) (cellVolume D.basis) (cellLaw D) :=
  ⟨(chart_continuous D).measurable,rfl⟩

abbrev Cell := Lp ℂ 2 (cellVolume D.basis)

def pullL2 : Lp ℂ 2 (cellLaw D) →ₗᵢ[ℂ] Cell D :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (chart_measure D)

theorem pull_surjective : Function.Surjective (pullL2 D) := by
  intro F
  let s := ZSpan.fundamentalDomain D.basis
  have hs : MeasurableSet s := ZSpan.fundamentalDomain_measurableSet _
  let e := s.restrict (torusMap D)
  have he : MeasurableEmbedding e :=
    ContinuousOn.measurableEmbedding hs (chart_continuous D).continuousOn (cell_injective D)
  let f := fun x : s => F x.val
  let g := Function.extend e f (fun _ => (0 : ℂ))
  have hg : Measurable g := he.measurable_extend
    ((Lp.stronglyMeasurable F).measurable.comp measurable_subtype_coe) measurable_const
  have ha : g ∘ torusMap D =ᵐ[cellVolume D.basis] F := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact he.injective.extend_apply f (fun _ => (0 : ℂ)) ⟨x,hx⟩
  have hl : MemLp g 2 (cellLaw D) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable
      (chart_continuous D).measurable.aemeasurable).mpr ((Lp.memLp F).ae_eq ha.symm)
  refine ⟨hl.toLp g,?_⟩
  change Lp.compMeasurePreserving _ (chart_measure D) (hl.toLp g) = F
  rw [Lp.toLp_compMeasurePreserving]
  exact Lp.ext (((hl.comp_measurePreserving (chart_measure D)).coeFn_toLp).trans ha)

end UV.CellSpectrum

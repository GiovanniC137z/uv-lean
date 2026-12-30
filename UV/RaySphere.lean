import UV.FurtherResidualCertificate
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The normalized surface measure on S³ is invariant under every orthogonal map. Pull back the defining cone, with no choice of angular parametrization. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


abbrev Sphere := Metric.sphere (0:V) 1
def area : Measure Sphere := (volume : Measure V).toSphere
def uniform : Measure Sphere := (area univ)⁻¹ • area

theorem area_ne : area univ ≠ 0 :=
  Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)

instance : IsFiniteMeasure area := by unfold area;infer_instance
instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel area_ne (measure_ne_top _ _)

def rotate (U : V ≃ₗᵢ[ℝ] V) (t : Sphere) : Sphere :=
  ⟨U t,by simp⟩

theorem rotate_cont (U : V ≃ₗᵢ[ℝ] V) : Continuous (rotate U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

theorem cone_eq (U : V ≃ₗᵢ[ℝ] V) (s : Set Sphere) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (rotate U ⁻¹' s)) =
    U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  simp only [mem_preimage,Set.mem_smul,mem_image]
  constructor
  · rintro ⟨r,hr,_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨r,hr,U z,⟨rotate U z,hz,rfl⟩,(map_smul U r z.val).symm⟩
  rintro ⟨r,hr,_,⟨z,hz,rfl⟩,he⟩
  have hh : rotate U (rotate U.symm z)=z := Subtype.ext (U.apply_symm_apply z.val)
  refine ⟨r,hr,U.symm z,⟨rotate U.symm z,by rwa [hh],rfl⟩,?_⟩
  apply U.injective
  rw [map_smul,U.apply_symm_apply,he]

theorem rotation (U : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (rotate U) uniform uniform := by
  have hc := (rotate_cont U).measurable
  refine ⟨hc,?_⟩
  ext s hs
  rw [Measure.map_apply hc hs,uniform,Measure.smul_apply,Measure.smul_apply,area,
    Measure.toSphere_apply' volume (hc hs),Measure.toSphere_apply' volume hs,cone_eq,
    U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

end UV.RayMargin

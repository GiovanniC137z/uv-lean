import UV.RelativeChordHessianLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Isotropy of the angularly integrated constant-field logarithm on the
four-dimensional Euclidean sector plane. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real UV.SectorPlane UV.HeatMaxwell
open scoped RealInnerProductSpace
local instance relativeChordSoftIsotropyMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance relativeChordSoftIsotropyBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

/-- The continuum logarithm is the same function of the field amplitude
along every unit direction. Reflection in the bisecting hyperplane gives
the requisite measure-preserving change of loop momentum. -/
theorem relative_chord_unit_log_eq (e m σ : ℝ) (u v : ConeUnitDirection) :
    continuumLogDensity e m σ u = continuumLogDensity e m σ v := by
  let L := (ℝ ∙ (u.val-v.val))ᗮ.reflection
  have hv : L u.val=v.val := Submodule.reflection_sub (u.property.trans v.property.symm)
  have hChord k : softChord σ (L k)=L (softChord σ k) := by simp only [softChord,map_smul,L.norm_map]
  have hLog k : softLog m (L k)=softLog m k := by simp only [softLog,L.norm_map]
  funext t
  unfold continuumLogDensity
  congr 1
  rw [←L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun k => constantFieldDensity e m σ k v t)]
  apply integral_congr_ae (ae_of_all _ (fun k => ?_))
  simp only [constantFieldDensity,←hv,←map_smul,←map_add,hChord,←map_sub,hLog]

/-- The one-quarter trace equals the actual response in each individual
unit polarization, also for a probe transverse to its external momentum. -/
theorem relative_chord_unit_hessian {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ) (u : ConeUnitDirection) :
    deriv (deriv (continuumLogDensity e m σ u)) 0 = relativeSoftResponse e m σ := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).map heatSectorCoordinates.symm
  rw [←relative_chord_continuum_hessian_trace hm hs e b]
  simp_rw [relative_chord_unit_log_eq e m σ (softBasisDirection b _) u]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end UV.RelativeSoft

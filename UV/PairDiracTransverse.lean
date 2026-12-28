import UV.PairPlanePhoton
import UV.ContinueWilsonIncidenceRouting

/-! The transverse propagator in a four-dimensional Euclidean
sector chart. Its direction is unit, including in data stored at
exceptional transfers. The projector is set to zero on the omitted
zero mode. Physical pole prescriptions are unchanged. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
abbrev Direction := SectorPlane.UnitVector OSFourSpace
def normal (k : OSFourSpace) : Direction :=
  ⟨if k=0 then (osAxis 0).val else ‖k‖⁻¹ • k,by
    by_cases h : k=0
    · rw [if_pos h];exact (osAxis 0).property
    rw [if_neg h,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]⟩

theorem restore (k : OSFourSpace) : ‖k‖ • (normal k).val=k := by
  by_cases h : k=0
  · simp [h]
  simp only [normal,if_neg h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem normal_meas : Measurable normal := by
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_singleton 0)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

theorem normal_cont {k : OSFourSpace} (hk : k≠0) : ContinuousAt normal k := by
  change Tendsto normal (𝓝 k) (𝓝 (normal k))
  rw [tendsto_subtype_rng]
  have e : (fun p : OSFourSpace => if p=0 then (osAxis 0).val else ‖p‖⁻¹ • p)
      =ᶠ[𝓝 k] (fun p => ‖p‖⁻¹ • p) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hk)).smul continuousAt_id).congr e.symm

def projectionT (a b : Direction) (k : OSFourSpace) : ℝ :=
  if k=0 then 0 else ⟪a.val,b.val⟫-⟪a.val,(normal k).val⟫*⟪b.val,(normal k).val⟫

theorem unit_pair (a b : Direction) : |⟪a.val,b.val⟫|≤1 := by
  simpa only [a.property,b.property,one_mul] using abs_real_inner_le_norm a.val b.val

theorem projection_bound (a b : Direction) (k : OSFourSpace) :
    |projectionT a b k|≤2 := by
  unfold projectionT
  split
  · norm_num
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [unit_pair a b,mul_le_mul (unit_pair a (normal k))
    (unit_pair b (normal k)) (abs_nonneg _) zero_le_one]

theorem projection_meas (a b : Direction) : Measurable (projectionT a b) := by
  have h := normal_meas.subtype_val
  unfold projectionT
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

theorem projection_cont (a b : Direction) {k : OSFourSpace} (hk : k≠0) :
    ContinuousAt (projectionT a b) k := by
  have h : ContinuousAt (fun p => (normal p).val) k :=
    continuousAt_subtype_val.comp (f:=normal) (normal_cont hk)
  have e : projectionT a b =ᶠ[𝓝 k] (fun p =>
      ⟪a.val,b.val⟫-⟪a.val,(normal p).val⟫*⟪b.val,(normal p).val⟫) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  apply ContinuousAt.congr _ e.symm
  fun_prop

end UV.PairPlane.Diagonal

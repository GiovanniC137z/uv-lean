import UV.EditionNodeRecoil
import UV.ContinuePairBoostPhaseSpace

/-! Lifting the longitudinal shell Jacobian to arbitrary spatial tests at a
specified unit axis in the sector plane. -/
noncomputable section
namespace UV.MassNode
open Real Set MeasureTheory UV.SectorPlane
open UV.PairCurvature (PairSpatialFrame PairTransverseCoordinates pairSpatialCoordinates
  pairSpatialCoordinates_preserving pairSpatialVector_eq pairSpatialVector
  pairTransverseEnergySq pairTransverseEnergySq_pos)
open scoped ENNReal InnerProductSpace

def boost (m z : ℝ) (n : UnitVector Spatial) (k : Spatial) :=
  k + ((cosh z - 1) * ⟪(n : Spatial),k⟫_ℝ + sinh z * √(m^2+‖k‖^2)) • (n : Spatial)

theorem frame (n : UnitVector Spatial) : ∃ b : PairSpatialFrame, b 0 = (n : Spatial) := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).restrict (fun _ ↦ (n : Spatial))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have he : i = j := Subtype.ext (i.property.trans j.property.symm)
    simp [he, real_inner_self_eq_norm_sq, n.property]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (mem_singleton _)⟩

theorem slicing (m : ℝ) (n : UnitVector Spatial) (b : PairSpatialFrame) (hb : b 0=(n:Spatial))
    (x z : ℝ) (v : PairTransverseCoordinates) :
    √(m^2+‖pairSpatialVector b x v‖^2) = axialFrequency (pairTransverseEnergySq m v) x ∧
    boost m z n (pairSpatialVector b x v) =
      pairSpatialVector b (axialBoostCoordinate (pairTransverseEnergySq m v) z x) v := by
  have hnorm : ‖pairSpatialVector b x v‖^2 = x^2 + ∑ i, (v i)^2 := by
    rw [pairSpatialVector,b.repr.symm.norm_map,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp only [PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,Real.norm_eq_abs,sq_abs]
  have he : √(m^2+‖pairSpatialVector b x v‖^2) = axialFrequency (pairTransverseEnergySq m v) x := by
    unfold axialFrequency pairTransverseEnergySq
    rw [hnorm]; congr 1; ring
  refine ⟨he,?_⟩
  unfold boost
  rw [he,←hb,← b.repr_apply_apply]
  apply b.repr.injective
  rw [map_add,map_smul,b.repr_self,pairSpatialVector,pairSpatialVector,
    b.repr.apply_symm_apply,b.repr.apply_symm_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [axialBoostCoordinate]; ring
  · simp

theorem invariant {m : ℝ} (hm : 0<m) (z : ℝ) (n : UnitVector Spatial)
    (g : Spatial → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ k, ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g k) =
    (∫⁻ k, ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g (boost m z n k)) := by
  obtain ⟨b,hb⟩ := frame n
  let e := pairSpatialCoordinates b
  have h := (pairSpatialCoordinates_preserving b).symm e
  have f (g : Spatial → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ k, ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g k) =
      ∫⁻ v : PairTransverseCoordinates, ∫⁻ x : ℝ,
        ENNReal.ofReal (1 / axialFrequency (pairTransverseEnergySq m v) x)*g (pairSpatialVector b x v) := by
    let G := fun k => ENNReal.ofReal (1 / √(m^2+‖k‖^2)) * g k
    have hG : Measurable G := by unfold G; fun_prop
    rw [← h.lintegral_comp_emb e.symm.measurableEmbedding G]
    change (∫⁻ q : ℝ × PairTransverseCoordinates, (G ∘ e.symm) q
      ∂(volume : Measure ℝ).prod (volume : Measure PairTransverseCoordinates)) = _
    rw [lintegral_prod_symm' _ (hG.comp e.symm.measurable)]
    apply lintegral_congr; intro v
    apply lintegral_congr; intro x
    simp only [Function.comp_apply,G,e,pairSpatialVector_eq,(slicing m n b hb x z v).1]
  have hp : Measurable (boost m z n) := by unfold boost; fun_prop
  rw [f g hg, f (fun k => g (boost m z n k)) (hg.comp hp)]
  apply lintegral_congr
  intro v
  have he := axialBoost_lintegral_shellWeight (pairTransverseEnergySq_pos hm v) z
    (fun x => ENNReal.ofReal 2*g (pairSpatialVector b x v))
  simp only [(slicing m n b hb _ z v).2]
  have hw (x : ℝ) : ENNReal.ofReal ((2*axialFrequency (pairTransverseEnergySq m v) x)⁻¹) *
      ENNReal.ofReal 2 = ENNReal.ofReal (1/axialFrequency (pairTransverseEnergySq m v) x) := by
    have h0 := axialFrequency_pos (pairTransverseEnergySq_pos hm v) x
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  simpa only [←mul_assoc,hw] using he.symm

end UV.MassNode

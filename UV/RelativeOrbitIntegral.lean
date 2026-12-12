import UV.RelativeOrbitCost

/-! Shift-uniform absolute estimates in the original joint variables. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P) {m σ C : ℝ} (hm : 0<m) (hσ : 0<σ) (g : ℝ)

include hm in
theorem mixed_bound (σ : ℝ) {F : ι → Spatial → B} (h : ∀ i, Measurable (F i))
    (i j : ι) (l : List ι) (hc : Integrable (cost q F (i::j::l)))
    (hb : (∫ k, cost q F (i::j::l) k) ≤ C) :
    let T := fun x => (walk q (insert (liftV F) m g σ) (i::j::l) x).trace
    Integrable T ∧ (∫ x, ‖T x‖) ≤ 2*(m⁻¹)^l.length * (Real.pi/m*C) := by
  intro T
  let D := fun ω => twoBandFrequencyBound m (ω+0)*twoBandFrequencyBound m (ω+(q i).1)
  let b := 2*(m⁻¹)^l.length
  obtain ⟨hi,hd⟩ := twoBand_frequency_product hm 0 (q i).1
  have hu := (hi.mul_prod hc).const_mul b
  have htr : Continuous (Matrix.trace : B → ℂ) := continuous_id.matrix_trace
  have ht : Measurable T := htr.measurable.comp (walk_measurable q h hm g σ (i::j::l))
  have ha := hu.mono' ht.aestronglyMeasurable (ae_of_all _ (pair_bound q hm g σ F i j l))
  refine ⟨ha,(integral_mono ha.norm hu (pair_bound q hm g σ F i j l)).trans ?_⟩
  rw [integral_const_mul]
  apply le_trans (le_of_eq (congrArg (b * ·) (integral_prod_mul (μ:=volume) (ν:=volume) D (cost q F (i::j::l)))))
  exact mul_le_mul_of_nonneg_left (mul_le_mul hd hb
    (integral_nonneg (cost_nonneg _ _ _)) (by positivity)) (by unfold b; positivity)

include hm hσ in
theorem single_bound (b : Spatial → ℂ) (hb : Measurable b) (hC : ∀ k, ‖b k‖ ≤ C) :
    let T := fun x : P => b x.2 * (R m g σ x * twoBandMix).trace
    Integrable T ∧ (∫ x, ‖T x‖) ≤
      2*C*((Real.pi/m)*(∫ k, |twoBandSpatialHop g σ k|)) := by
  intro T
  have ht : Integrable T := by
    simpa [T,R] using twoBand_single_spatial_contact_integrable hm hσ g 0 0 b hb hC
  have hf := (twoBand_frequency_integral hm).1
  have hh := twoBand_spatial_hop_integrable g hσ
  have hd := (hf.mul_prod hh).const_mul (2*C)
  refine ⟨ht,(integral_mono ht.norm hd ?_).trans_eq ?_⟩
  · intro x
    change ‖b x.2 * (R m g σ x * twoBandMix).trace‖ ≤ _
    unfold R
    rw [norm_mul]
    have h := mul_le_mul (hC x.2) (twoBand_contact_trace_bound hm (twoBandSpatialHop g σ x.2) x.1)
      (norm_nonneg _) ((norm_nonneg _).trans (hC x.2))
    convert h using 1
    ring
  · rw [integral_const_mul,←(twoBand_frequency_integral hm).2]
    exact congrArg (2*C * ·) (integral_prod_mul (μ:=volume) (ν:=volume) (fun x => (twoBandFrequencyBound m x)^2) (fun k => |twoBandSpatialHop g σ k|))
end UV.SectorPlane.RelativeOrbit

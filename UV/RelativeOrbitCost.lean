import UV.RelativeOrbitTemporal
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P) {F : ι → Spatial → B}
  {C : ℝ} (hC : 0≤C) (hf : ∀ i k, ‖F i k‖ ≤ C) (h : ∀ i, Measurable (F i))

include hC hf h in
theorem spatial_cost (l : List ι) {i : ι} (hi : i ∈ l)
    (hi' : Integrable (fun k => ‖F i k‖)) (hb : (∫ k, ‖F i k‖) ≤ C) :
    Integrable (cost q F l) ∧ (∫ k, cost q F l k) ≤ C^l.length := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hme : AEStronglyMeasurable (cost q F (j::l)) volume := (cost_measurable q h (j::l)).aestronglyMeasurable
    rw [List.length_cons,pow_succ']
    rcases List.mem_cons.mp hi with he|he
    · subst j
      have hd (k) : cost q F (i::l) k ≤ ‖F i k‖ * C^l.length :=
        mul_le_mul_of_nonneg_left (cost_sup q hC hf l _) (norm_nonneg _)
      have hu := hi'.mul_const (C^l.length)
      have ht := hu.mono' hme (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (cost_nonneg _ _ _ _)]
        exact hd k)
      exact ⟨ht,(integral_mono ht hu hd).trans (by rw [integral_mul_const]
                                                   exact mul_le_mul_of_nonneg_right hb (by positivity))⟩
    · obtain ⟨hg,hh⟩ := ih he
      have ht := measurePreserving_add_right (volume : Measure Spatial) (q j).2
      have hu : Integrable (fun k => C * cost q F l (k+(q j).2)) :=
        (ht.integrable_comp_of_integrable hg).const_mul C
      have hd (k) : cost q F (j::l) k ≤ C * cost q F l (k+(q j).2) :=
        mul_le_mul_of_nonneg_right (hf j k) (cost_nonneg _ _ _ _)
      have hx := hu.mono' hme (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (cost_nonneg _ _ _ _)]
        exact hd k)
      refine ⟨hx,(integral_mono hx hu hd).trans ?_⟩
      rw [integral_const_mul,ht.integral_comp (Homeomorph.addRight (q j).2).measurableEmbedding]
      exact mul_le_mul_of_nonneg_left hh hC

def liftV (V : ι → Spatial → B) (i : ι) (x : P) := V i x.2
variable {m : ℝ} (hm : 0<m) (g σ : ℝ)
set_option maxHeartbeats 300000 in
include hm h in
theorem walk_measurable (l : List ι) :
    Measurable (walk q (insert (liftV F) m g σ) l) := by
  have hc : Continuous (fun x : P => (twoBandSpatialHop g σ x.2,x.1)) := by fun_prop
  have hr := (continuous_twoBandResolvent hm).comp hc
  simp only [Function.comp_def] at hr
  change Continuous (R m g σ) at hr
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [walk,insert,liftV]
    apply Measurable.mul
    · exact hr.measurable.mul ((h i).comp measurable_snd)
    · exact ih.comp (measurable_id.add_const (q i))

include hm in
theorem walk_bound (F : ι → Spatial → B) (l : List ι) (x : P) :
    ‖walk q (insert (liftV F) m g σ) l x‖ ≤ (m⁻¹)^l.length * cost q F l x.2 := by
  induction l generalizing x with
  | nil => simp [walk,cost]
  | cons i l ih =>
    have hR : ‖R m g σ x‖ ≤ m⁻¹ := (twoBand_resolvent_bound hm _ _).1.trans
      (twoBand_resolvent_bound hm (twoBandSpatialHop g σ x.2) x.1).2
    rw [walk,List.length_cons,pow_succ',cost]
    apply (norm_mul_le _ _).trans
    refine (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (ih (x+q i)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [Prod.snd_add,liftV]
    ring

include hm in
theorem pair_bound (F : ι → Spatial → B) (i j : ι) (l : List ι) (x : P) :
    ‖(walk q (insert (liftV F) m g σ) (i::j::l) x).trace‖ ≤
      (2*(m⁻¹)^l.length) * ((twoBandFrequencyBound m (x.1+0) *
        twoBandFrequencyBound m (x.1+(q i).1)) * cost q F (i::j::l) x.2) := by
  let T := insert (liftV F) m g σ
  have ht (a : ι) (y : P) : ‖T a y‖ ≤ twoBandFrequencyBound m y.1 * ‖F a y.2‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (twoBand_resolvent_bound hm _ _).1 (norm_nonneg _))
  have hn (a : ι) (y : P) := (norm_nonneg _).trans (ht a y)
  apply (twoBand_trace_norm _).trans
  rw [walk,walk]
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (ht i x) ((norm_mul_le _ _).trans (mul_le_mul (ht j (x+q i))
      (walk_bound q hm g σ F l _) (norm_nonneg _) (hn _ _))) (norm_nonneg _) (hn _ _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  simp only [cost,Prod.snd_add,Prod.fst_add,add_zero]
  ring
end UV.SectorPlane.RelativeOrbit

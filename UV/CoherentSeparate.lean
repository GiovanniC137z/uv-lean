import UV.CoherentMomentum

/-! Conditional translation in the remaining momenta is performed inside an absolutely integrable product. No assumption on the determinant enters this elimination. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



theorem first_slot {f : Space n → ℝ} (hf : Integrable f (mp n)) :
    Integrable (fun k => f (k 0)) (momenta 1 n) ∧
    (∫ k,f (k 0) ∂momenta 1 n) = ∫ x,f x ∂mp n := by
  have p := measurePreserving_piUnique (fun _ : Fin 1 => mp n)
  exact ⟨p.integrable_comp_of_integrable hf,p.integral_comp' f⟩

theorem separate {F : (Fin (h+1) → Space n) → ℝ} (hc : Continuous F) (hn : ∀ k,0≤F k)
    {b : Space n → ℝ} (hb : Integrable b (mp n))
    {g : (Fin h → Space n) → ℝ} (hg : Integrable g (momenta h n))
    (a : Space n → Fin h → Space n)
    (he : ∀ x y,F (Fin.cons x y) = b x*g (y + a x)) :
    Integrable F (momenta (h+1) n) ∧
      (∫ k,F k ∂momenta (h+1) n)=(∫ x,b x ∂mp n)*(∫ y,g y ∂momenta h n) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (h+1) => Space n) 0).symm
  have hp : MeasurePreserving e ((mp n).prod (momenta h n)) (momenta (h+1) n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (h+1) => mp n) 0).symm
  have hstep (x : Space n) (y : Fin h → Space n) : (F ∘ e) (x,y)=b x*g (y+a x) := by
    rw [←he]
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hi (x : Space n) :
      (∫ y,(F ∘ e) (x,y) ∂momenta h n)=b x*(∫ y,g y ∂momenta h n) := by
    simp_rw [hstep]
    rw [integral_const_mul,integral_add_right_eq_self]
  have full : Integrable (F ∘ e) ((mp n).prod (momenta h n)) := by
    apply (integrable_prod_iff (hc.measurable.comp e.measurable).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun x => ?_,?_⟩
    · simp_rw [hstep]
      exact (hg.comp_add_right _).const_mul _
    have hi' (x : Space n) (y : Fin h → Space n) : ‖(F ∘ e) (x,y)‖=(F ∘ e) (x,y) :=
      Real.norm_of_nonneg (hn _)
    simp_rw [hi',hi]
    exact hb.mul_const _
  refine ⟨(hp.integrable_comp_emb e.measurableEmbedding).mp full, ?_⟩
  rw [←hp.integral_comp' F]
  change (∫ z,(F ∘ e) z ∂_) = _
  rw [integral_prod _ full]
  simp_rw [hi]
  rw [integral_mul_const]

end UV.CoherentVisit

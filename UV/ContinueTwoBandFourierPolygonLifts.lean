import UV.ContinueTwoBandFourierPolygon
import UV.ContinueTwoBandFourierLiftStep

/-! Absolute summation over independently chosen lifts of every directed
edge can be interchanged with the single integral over the polygon vertices. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

private theorem product_bounds {ι : Type*} {n : ℕ} (c : Fin n → ι → ℝ)
    (hc : ∀ j, Summable (c j)) (hp : ∀ j w, 0 ≤ c j w) :
    Summable (fun k : Fin n → ι => ∏ j, c j (k j)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ι)).summable_iff.mp
    have h := (hc 0).mul_of_nonneg (ih (fun j => c j.succ) (fun j => hc j.succ) (fun j => hp j.succ))
      (hp 0) (fun k => Finset.prod_nonneg fun j _ => hp j.succ (k j))
    apply h.congr; intro k
    simp [Fin.consEquiv,Fin.prod_univ_succ]

private theorem product_windings {ι : Type*} {n : ℕ} (f : Fin n → ι → ℂ) (z : Fin n → ℂ)
    (hf : ∀ j, Summable (fun w => ‖f j w‖)) (hs : ∀ j, HasSum (f j) (z j)) :
    HasSum (fun k : Fin n → ι => ∏ j, f j (k j)) (∏ j, z j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ι)).hasSum_iff.mp
    have ht := ih (fun j => f j.succ) (fun j => z j.succ) (fun j => hf j.succ) (fun j => hs j.succ)
    have hN := product_bounds (fun (j : Fin n) w => ‖f j.succ w‖) (fun j => hf j.succ) (fun _ _ => norm_nonneg _)
    have hNx : Summable (fun k : Fin n → ι => ‖∏ j, f j.succ (k j)‖) := by simpa only [norm_prod] using hN
    have h := (summable_mul_of_summable_norm (hf 0) hNx).hasSum
    rw [←tsum_mul_tsum_of_summable_norm (hf 0) hNx,(hs 0).tsum_eq,ht.tsum_eq,←Fin.prod_univ_succ] at h
    apply h.congr_fun; intro k
    simp [Fin.consEquiv,Fin.prod_univ_succ]

theorem twoBand_polygon_winding_sum (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ a b c : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin (2*n+2) => twoBandSlabMeasure T a b c)
    let F := fun (w : Fin (2*n+2) → TwoBandWinding) (v : Fin (2*n+2) → TwoBandPoint) =>
      ∏ j : Fin (2*n+2), twoBandSlabWindingHop (if j.val%2=0 then false else true) A φ m q g σ a b c
        (w j) (v j) (v (finRotate _ j))
    Summable (fun w => ∫ v, ‖F w v‖ ∂μ) ∧ HasSum (fun w => ∫ v, F w v ∂μ)
      (twoBandSlabClosedCycle T hA hφ hm q g hσ ha hb hc n) := by
  intro μ F
  let E := fun j : Fin (2*n+2) => twoBandSlabWindingExpansion (if j.val%2=0 then false else true) hA hφ hm q g hσ ha hb hc
  let cost := fun w : Fin (2*n+2) → TwoBandWinding => ∏ j, ((E j).term (w j)).bound
  have hC : Summable cost := product_bounds _ (fun j => (E j).summable_bound) (fun j w => ((E j).term w).nonneg)
  have hf (w) : Measurable (F w) := Finset.measurable_prod _ (fun i _ => ((E i).term (w i)).measurable.comp
    (show Measurable (fun v : Fin (2*n+2) → TwoBandPoint => (v i,v (finRotate _ i))) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply _)))
  have hB (w v) : ‖F w v‖ ≤ cost w := by
    unfold F cost
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ((E j).term (w j)).bounded _ _)
  have hi (w) : Integrable (F w) μ := (integrable_const (cost w)).mono' (hf w).aestronglyMeasurable (ae_of_all _ (hB w))
  have hN : Summable (fun w => ∫ v, ‖F w v‖ ∂μ) := by
    apply (hC.mul_right (μ.real Set.univ)).of_nonneg_of_le (fun w => integral_nonneg (fun _ => norm_nonneg _))
    intro w
    simpa only [integral_const,smul_eq_mul,mul_comm] using integral_mono (hi w).norm (integrable_const (cost w)) (hB w)
  refine ⟨hN,?_⟩
  have he (v : Fin (2*n+2) → TwoBandPoint) := product_windings
    (fun j w => ((E j).term w).val (v j) (v (finRotate _ j))) _
    (fun j => (E j).summable_bound.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ((E j).term i).bounded _ _))
    (fun j => (E j).hasSum (v j) (v (finRotate _ j)))
  have h := hasSum_integral_of_summable_integral_norm hi hN
  rw [twoBand_slab_closed_polygon]
  convert h using 1
  apply integral_congr_ae
  exact ae_of_all _ (fun v => (he v).tsum_eq.symm)

end UV.SectorPlane

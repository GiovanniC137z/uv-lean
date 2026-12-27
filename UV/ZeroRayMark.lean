import UV.ZeroRayDifference
import UV.ZeroRayEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the actual heat-link contacts under the probability
law of the path fractions. The extra direction is the same unit spatial
direction at each variation, with the scalar speed outside the mark. -/

noncomputable section
open Filter Set Real MeasureTheory Metric UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft
open scoped Topology Matrix.Norms.L2Operator ContDiff
namespace UV.RayDifference

local instance rayMarkMeasurable : MeasurableSpace DiracMatrix := borel _
local instance rayMarkBorel : BorelSpace DiracMatrix := ⟨rfl⟩

set_option maxHeartbeats 800000

theorem moving_mark {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace)
    (v : UnitVector OSFourSpace) (k : OSFourSpace) (a t : ℝ) :
    HasDerivAt (fun s => mark σ u (k + (a * s) • v.val))
      (a • mark σ (Fin.cons v u) (k + (a * t) • v.val)) t := by
  let z := fun s : ℝ => k + (a * s) • v.val
  have h : HasDerivAt z (a • v.val) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul a).smul_const v.val).const_add k
  have hi := (kinetic_smooth σ).differentiable_iteratedFDeriv
    (m := n) (by exact_mod_cast ENat.coe_lt_top n)
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => OSFourSpace)
    DiracMatrix (fun i => (u i).val)
  have hd := L.hasFDerivAt.comp_hasDerivAt t
    ((hi (z t)).hasFDerivAt.comp_hasDerivAt t h)
  have heq : mark σ (Fin.cons v u) (z t) =
      L (fderiv ℝ (iteratedFDeriv ℝ n (kinetic σ)) (z t) v.val) := by
    rw [mark, iteratedFDeriv_succ_apply_left]
    simp [L]
    congr 1
    funext i
    change ((Fin.cons v u : Fin (n+1) → UnitVector OSFourSpace) i.succ).val = (u i).val
    rw [Fin.cons_succ]
  change HasDerivAt _ (a • mark σ (Fin.cons v u) (z t)) t
  rw [heq]
  rw [map_smul, map_smul] at hd
  exact hd

/-- The vertex with zero transfer in each cube coordinate recovers a
single translated mark. This gives the same packet estimate for all
affine shifts bounded by L, with no loss at the boundary of the cube. -/
theorem translated_mark {κ α : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hN : 4 * α ≤ (N : ℝ)) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin (n+1) → UnitVector OSFourSpace)
      (r : Depth) (k q : OSFourSpace), ‖q‖ ≤ L →
      ‖mark (softDepthWidth κ α r) u (k + q)‖ ≤
        C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
  obtain ⟨K,hK,H⟩ := charged_contact_moment_all_widths n 6
  let B := K * (sqrt κ) ^ n * (((min (sqrt κ) 1) ^ 4)⁻¹) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B * (1 + L) ^ 6, by positivity, ?_⟩
  intro u r k q hq
  let σ := softDepthWidth κ α r
  let w : Vertex n := ⟨u, fun _ => 0, q⟩
  have hs : 0 < σ := sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have ht : w.transferSize ≤ 1 + L := by simpa [w, Vertex.transferSize] using hq
  have ht' : 0 ≤ w.transferSize := by unfold Vertex.transferSize; positivity
  have hr := r.property.1
  have hb : (1 + ‖k‖) ^ 6 * ‖w.contact σ k‖ ≤ B * ((r : ℝ)⁻¹) ^ N * (1 + L) ^ 6 :=
    (H w σ hs k).trans (mul_le_mul (width_cost hκ hα hK hN n r)
      (pow_le_pow_left₀ ht' ht 6) (by positivity) (by positivity))
  have he : w.contact σ k = mark σ u (k + q) := by
    simp [w, Vertex.contact, contactAverage, chordShift]
  rw [he] at hb
  rw [normalPacketWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hb.trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def slice {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace)
    (v : UnitVector OSFourSpace) (k : OSFourSpace) (a w : Ω → ℝ) (t : ℝ) (x : Ω) :=
  w x • mark σ u (k + (a x * t) • v.val)

def averaged {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace)
    (v : UnitVector OSFourSpace) (k : OSFourSpace) (a w : Ω → ℝ) (t : ℝ) :=
  ∫ x, slice σ u v k a w t x ∂μ

theorem slice_measurable {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace)
    (v : UnitVector OSFourSpace) (k : OSFourSpace) {a w : Ω → ℝ}
    (ha : Measurable a) (hw : Measurable w) (t : ℝ) :
    Measurable (slice σ u v k a w t) :=
  hw.smul ((mark_continuous σ u).measurable.comp
    (measurable_const.add ((ha.mul_const t).smul measurable_const)))

omit [MeasurableSpace Ω] in
theorem slice_bound {κ α : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hN : 4 * α ≤ (N : ℝ)) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin (n+1) → UnitVector OSFourSpace)
      (v : UnitVector OSFourSpace) (r : Depth) (k : OSFourSpace) (a w : Ω → ℝ)
      (x : Ω), |a x| ≤ L → |w x| ≤ L → ∀ t ∈ window,
      ‖slice (softDepthWidth κ α r) u v k a w t x‖ ≤
        C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
  obtain ⟨K,hK,H⟩ := translated_mark hκ hα hN n (show 0 ≤ L * 5 by positivity)
  refine ⟨L * K, by positivity, ?_⟩
  intro u v r k a w x ha hw t ht
  have hq : ‖(a x * t) • v.val‖ ≤ L * 5 := by
    rw [norm_smul, v.property, mul_one, Real.norm_eq_abs, abs_mul]
    have ht' : |t| ≤ 5 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    exact mul_le_mul ha ht' (abs_nonneg _) hL
  rw [slice, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hw (H u r k _ hq) (norm_nonneg _) hL).trans_eq (by ring)

theorem averaged_good {κ α : ℝ} {N : ℕ} (hκ : 0 < κ) (hα : 0 < α)
    (hN : 4 * α ≤ (N : ℝ)) (j n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin (n+1) → UnitVector OSFourSpace)
      (v : UnitVector OSFourSpace) (r : Depth) (k : OSFourSpace) (a w : Ω → ℝ),
      Measurable a → Measurable w → (∀ᵐ x ∂μ, |a x| ≤ L) → (∀ᵐ x ∂μ, |w x| ≤ L) →
      Good j (averaged μ (softDepthWidth κ α r) u v k a w)
        (C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k) := by
  induction j generalizing n L with
  | zero =>
    obtain ⟨C,hC,H⟩ := slice_bound (Ω := Ω) hκ hα hN n hL
    refine ⟨C,hC,?_⟩
    intro u v r k a w _ _ ha hw
    change ∀ t ∈ window, ‖averaged μ _ _ _ _ _ _ t‖ ≤ _
    intro t ht
    have hb := (ha.and hw).mono fun x hx => H u v r k a w x hx.1 hx.2 t ht
    simpa only [averaged, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using norm_integral_le_of_norm_le_const hb
  | succ j ih =>
    let D := L + L * L
    have hD : 0 ≤ D := by unfold D; positivity
    obtain ⟨C,hC,H⟩ := slice_bound (Ω := Ω) hκ hα hN n hL
    obtain ⟨C',hC',H'⟩ := slice_bound (Ω := Ω) hκ hα hN (n+1) hD
    obtain ⟨B,hB,Hb⟩ := ih (n+1) hD
    refine ⟨C + B, by positivity, ?_⟩
    intro u v r k a w hma hmw ha hw
    let σ := softDepthWidth κ α r
    let u' : Fin (n+1+1) → UnitVector OSFourSpace := Fin.cons v u
    let w' := fun x => w x * a x
    have ha' : ∀ᵐ x ∂μ, |a x| ≤ D :=
      ha.mono fun _ h => h.trans (le_add_of_nonneg_right (by positivity))
    have hw' : ∀ᵐ x ∂μ, |w' x| ≤ D := by
      filter_upwards [ha,hw] with x hx hy
      rw [show w' x = w x * a x from rfl, abs_mul]
      exact (mul_le_mul hy hx (abs_nonneg _) hL).trans (le_add_of_nonneg_left hL)
    have hr := r.property.1
    have hn : 0 ≤ normalPacketWeight k := by unfold normalPacketWeight; positivity
    have hc (t : ℝ) (ht : t ∈ window) :=
      (ha.and hw).mono fun x hx => H u v r k a w x hx.1 hx.2 t ht
    refine ⟨fun t ht => ?_, averaged μ σ u' v k a w', fun t ht => ?_, ?_⟩
    · have h : ‖averaged μ σ u v k a w t‖ ≤ C * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k := by
        simpa only [averaged, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using norm_integral_le_of_norm_le_const (hc t ht)
      exact h.trans (by gcongr; exact le_add_of_nonneg_right hB)
    · obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (show IsOpen window from isOpen_Ioo) t ht
      let F := slice σ u v k a w
      let G := slice σ u' v k a w'
      have hm (s : ℝ) := (slice_measurable σ u v k hma hmw s).aestronglyMeasurable (μ := μ)
      have hi : Integrable (F t) μ := Integrable.of_bound (hm t) _ (hc t ht)
      have hd : ∀ᵐ x ∂μ, ∀ s ∈ ball t ε, HasDerivAt (fun y => F y x) (G s x) s :=
        ae_of_all _ fun x s _ => by
          simpa only [F,G,slice,w',u',mul_smul] using
            (moving_mark σ u v k (a x) s).fun_const_smul (w x)
      have hbd : ∀ᵐ x ∂μ, ∀ s ∈ ball t ε, ‖G s x‖ ≤ C' * ((r : ℝ)⁻¹) ^ N * normalPacketWeight k :=
        (ha'.and hw').mono fun x hx s h => H' u' v r k a w' x hx.1 hx.2 s (he h)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hε
        (Eventually.of_forall hm) hi
        (slice_measurable σ u' v k hma (hmw.mul hma) t).aestronglyMeasurable
        hbd (integrable_const _) hd).2
    · exact relax (Hb u' v r k a w' hma (hmw.mul hma) ha' hw')
        (by gcongr; exact le_add_of_nonneg_left hC)

end UV.RayDifference

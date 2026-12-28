import UV.ZeroSlotVariation

/-! The mass primitive retains the finite difference bounds. Each induction step commutes a single subtraction through both absolutely convergent integrals. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

open private mass_integrable from UV.HeatLinkEachLeg
variable {r n : ℕ} {m a : ℝ}

def primitive (m : ℝ) (F : ℝ → Soft.Field r) (p : Q r) :=
  (∫ v in Ioi m, ∫ k,F (max m v) p k).trace

theorem primitive_osc (n : ℕ) (F : ℝ → Soft.Field r) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ioi m))
    (hint : ∀ p,IntegrableOn (fun v => ∫ k,F (max m v) p k) (Ioi m))
    (H : ∀ v,m≤v → Mixed true n (g v) (F v)) :
    Osc n (4 * ∫ v in Ioi m,g v) (primitive m F) := by
  induction n generalizing F g with
  | zero =>
    intro p
    apply (wilson_trace_le_opnorm _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae (hint p).norm hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : m≤v := le_of_lt hv
    rw [max_eq_right hv']
    exact (norm_integral_le_integral_norm _).trans (((H v hv').cap p).mass rfl).2
  | succ n ih =>
    refine ⟨(ih F g hg hint (fun v h => (H v h).drop)).bound,fun i x => ?_⟩
    let G := fun v => step i x (F v)
    have he (v : ℝ) (p : Q r) :
        (∫ k,G (max m v) p k) =
          (∫ k,F (max m v) (p+Pi.single i x) k) - ∫ k,F (max m v) p k :=
      integral_sub (((H _ (le_max_left m v)).cap _).mass rfl).1
        (((H _ (le_max_left m v)).cap _).mass rfl).1
    have hi (p) : IntegrableOn (fun v => ∫ k,G (max m v) p k) (Ioi m) := by
      simp_rw [he]
      exact (hint _).sub (hint _)
    have ht : vary i x (primitive m F) = primitive m G := by
      funext p
      simp only [vary,primitive,he]
      rw [integral_sub (hint _) (hint _),Matrix.trace_sub]
    rw [ht,mul_assoc,←integral_mul_const]
    refine ih G (fun v => g v * ‖x‖) (hg.mul_const _) hi ?_
    intro v hv
    exact ((H v hv).2 i x).mono
      (mul_le_mul_of_nonneg_left (min_le_right ..) (H v hv).nn)

theorem all_slots (hr : 0<r) (ha : 0<a) (hm : 0<m) (n : ℕ) :
    ∃ C : ℝ,∀ u : Fin r → UnitVector K,
      Osc n C (fun p => (loopMatrix a m u p).trace) := by
  let T := (Finset.univ : Finset (Fin r))
  have ht : T.Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨B,_,H⟩ := mixed_jet n hm ha T ht
  obtain ⟨_,_,J⟩ := integrated_massJet_soft hr hm ha
  refine ⟨4 * ∫ v in Ioi m,B*v⁻¹^2,fun u => ?_⟩
  exact primitive_osc n (fun v q => massJet v a u q T) _ (mass_integrable hm B)
    (fun p => (J u p).1.integral_prod_left) (fun v hv => H v hv u)

theorem missing_leg (hr : 0<r) (ha : 0<a) (hm : 0<m) (u : Fin r → UnitVector K)
    (p : Q r) (i : Fin r) (hi : p i=0) :
    (loopMatrix a m u p).trace = 0 := by
  obtain ⟨_,_,H⟩ := integrated_massJet_soft hr hm ha
  have h : (∏ j,w (p j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,w])
  have hh := (H u p).2
  rw [h,mul_zero] at hh
  have hz := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  unfold loopMatrix
  rw [hz,Matrix.trace_zero]

end UV.DoubleSoft
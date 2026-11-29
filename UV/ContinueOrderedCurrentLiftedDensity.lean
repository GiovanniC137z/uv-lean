import UV.ContinueOrderedCurrentLiftedLoop

/-! The averaged closed-path density at fixed electric order and zero
background. All winding terms are constructed explicitly. Their
exponential volume estimate survives the infinite hopping sum. -/

noncomputable section

open MeasureTheory Finset Filter
open scoped Topology

namespace UV.SectorPlane.OrderedTwoBandPath

def liftedMarks {N M : ℕ} (mk : Fin M → ElectricMark) (q a : ℝ) (z : Fin N → OrderedHopStep) : ℂ :=
  markReadout mk q a * ∏ i, liftedCurrent (mk i) z

theorem lifted_marks_continuous {N M : ℕ} (mk : Fin M → ElectricMark) (q a : ℝ) :
    Continuous (liftedMarks (N := N) mk q a) :=
  continuous_const.mul (continuous_finset_prod _ fun i _ => lifted_current_continuous (mk i))

theorem lifted_marks_bound {N M : ℕ} (mk : Fin M → ElectricMark) (q a : ℝ) (z : Fin N → OrderedHopStep) :
    ‖liftedMarks mk q a z‖ ≤ ‖markReadout mk q a‖ * (1+∑ j, orderedHopLength (z j))^M := by
  rw [liftedMarks,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := prod_le_prod (s := univ) (fun i _ => norm_nonneg (liftedCurrent (mk i) z))
    (fun i _ => (lifted_current_bound (mk i) z).trans (le_add_of_nonneg_left zero_le_one))
  simpa only [prod_const,card_univ,Fintype.card_fin] using h

def liftedMarkedLog {M n : ℕ} (mk : Fin M → ElectricMark) (q a m σ g L : ℝ) (w : OrderedHopWinding)
    (d : Fin n → OrderedHopStep) : ℂ :=
  let z := windingSteps L w d
  liftedMarks mk q a z * liftedLogWord m σ g z

theorem lifted_marked_measurable {M n : ℕ} (mk : Fin M → ElectricMark) (q a m σ g L : ℝ) (w : OrderedHopWinding) :
    Measurable (liftedMarkedLog (n := n) mk q a m σ g L w) :=
  ((lifted_marks_continuous mk q a).measurable.mul (lifted_log_measurable m σ g)).comp
    (winding_steps_continuous L w).measurable

theorem lifted_marked_bound {M n : ℕ} (mk : Fin M → ElectricMark) (q a m : ℝ) {σ : ℝ} (hσ : 0<σ)
    (g L : ℝ) (w : OrderedHopWinding) (d : Fin n → OrderedHopStep) :
    ‖liftedMarkedLog mk q a m σ g L w d‖ ≤ (2*‖markReadout mk q a‖)*orderedHopWindCost m σ g L 0 M w d := by
  let z := windingSteps L w d
  have hs := lifted_marks_bound mk q a z
  have hw := lifted_log_bound hσ m g z
  have hlen : 0 ≤ ∑ j, orderedHopLength (z j) := sum_nonneg fun _ _ => orderedHop_length_nonneg _
  have hprod : (∏ j, orderedHopDensity m σ (z j)) =
    orderedHopDensity m σ (orderedHopWindClose L w d) * ∏ i, orderedHopDensity m σ (d i) := by rw [Fin.prod_univ_succ]; rfl
  apply (norm_mul _ _).le.trans
  apply (mul_le_mul hs hw (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _))).trans_eq
  rw [hprod,show (∑ j, orderedHopLength (z j)) = _ from winding_steps_length L w d]
  simp only [orderedHopWindCost,pow_zero,mul_one]
  ring

private theorem winding_sum_split {M n : ℕ} (mk : Fin M → ElectricMark) (q a : ℝ)
    {m σ g L : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (hL : 1≤L) (d : Fin n → OrderedHopStep) :
    let W := liftedMarkedLog (n := n) mk q a m σ g L
    Summable (fun w => ‖W w d‖) ∧ (∑' w, W w d) = W 0 d + orderedHopNonzeroWord W d := by
  intro W
  let A := fun w : OrderedHopWinding => if w = 0 then W 0 d else 0
  let B := fun w : OrderedHopWinding => if w = 0 then 0 else W w d
  have ha : HasSum A (W 0 d) := hasSum_ite_eq 0 _
  have hb : Summable (fun w => ‖B w‖) := by
    apply ((orderedHop_nonzero_cost_summable hσ hg hL 0 M d).mul_left (2*‖markReadout mk q a‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro w
    by_cases h : w=0
    · simp [B,h]
    · simpa only [B,h,if_false,W] using lifted_marked_bound mk q a m hσ g L w d
  have he (w) : A w + B w = W w d := by by_cases h : w=0 <;> simp [A,B,h]
  have han : Summable (fun w => ‖A w‖) := by
    simpa [A,apply_ite] using (hasSum_ite_eq (0 : OrderedHopWinding) ‖W 0 d‖).summable
  refine ⟨(han.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => (he w ▸ norm_add_le (A w) (B w))),?_⟩
  simpa only [he,orderedHopNonzeroWord,B] using (ha.add hb.of_norm.hasSum).tsum_eq

/-- The width and the hopping gap are fixed. The temporal and spatial
sizes may tend to infinity at independent rates. Each winding carries
the physical currents, both signed slots, and the log coefficient. -/
theorem lifted_density_to_logarithm {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0≤a)
    {M : ℕ} (mk : Fin M → ElectricMark) (q : ℝ) (T L : ℝ → ℝ)
    (hT : Tendsto T atTop atTop) (hL : Tendsto L atTop atTop) :
    Tendsto (fun R : ℝ => ∑' n, ∫ d : Fin n → OrderedHopStep, (orderedHopReturnSlabFraction (T R) d : ℂ) *
      ∑' w, liftedMarkedLog mk q a m σ g (L R) w d)
      atTop (𝓝 (mixedVariation ((List.ofFn mk).map fun j => j.tests a) ((neutralMatterSeries hσ hg).logarithm q) 0)) := by
  let V := fun (n : ℕ) (d : Fin n → OrderedHopStep) => liftedMarks mk q a (orderedHopStepAt d)
  let D := 2*‖markReadout mk q a‖
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (norm_nonneg _)
  have hv (n) : Measurable (V n) :=
    (lifted_marks_continuous mk q a).measurable.comp (continuous_pi (fun j => orderedHop_stepAt_continuous j)).measurable
  have hb (n d) : ‖V n d‖ ≤ D*(1+(n:ℝ))^0*(1+orderedHopPathLength d)^M := by
    have h := lifted_marks_bound mk q a (orderedHopStepAt d)
    rw [orderedHop_length_sum] at h
    simp only [pow_zero,mul_one]
    apply h.trans (mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith [orderedHop_path_length_nonneg d]) _))
    dsimp [D]; linarith [norm_nonneg (markReadout mk q a)]
  let W := fun L (n : ℕ) => liftedMarkedLog (n := n) mk q a m σ g L
  have hlim := orderedHop_joint_density_limit hσ hg hD 0 M (fun _ _ _ _ => 0) (fun _ _ _ => measurable_const)
    V hv hb W (fun L _ w => lifted_marked_measurable mk q a m σ g L w)
    (fun L _ _ w d _ => lifted_marked_bound mk q a m hσ g L w d) T L hT hL
  have h0 (L n d) : W L n 0 d = V n d * orderedHopLogWord m σ g (fun _ _ _ => 0) d := by
    simp only [W,V,liftedMarkedLog,winding_steps_zero,lifted_log_return]
  have hfinal : (∑' n, ∫ d, V n d * orderedHopLogWord m σ g (fun _ _ _ => 0) d) =
      mixedVariation ((List.ofFn mk).map fun j => j.tests a) ((neutralMatterSeries hσ hg).logarithm q) 0 := by
    rw [neutral_logarithm_fourier hσ hg ha]
    apply tsum_congr
    intro n
    rw [←marked_log_fourier_term mk (lt_of_le_of_lt (by positivity : 0≤2*|g|) hg) hσ g n,←integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [V,liftedMarks,lifted_current_return,mul_assoc]
  rw [←hfinal]
  apply hlim.congr'
  filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ))] with R hR
  apply tsum_congr
  intro n
  apply integral_congr_ae (ae_of_all _ fun d => ?_)
  rw [(winding_sum_split mk q a hσ hg hR d).2,←h0 (L R) n d]

end UV.SectorPlane.OrderedTwoBandPath

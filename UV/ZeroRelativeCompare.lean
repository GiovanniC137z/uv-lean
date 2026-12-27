import UV.ZeroRelativeWindow
import UV.ZeroScaledPacket
import UV.ChordFinishSource

/-! Absolute trace and Hilbert–Schmidt control of the background
difference. High frequencies use the ordinary inverse-sixth-power
bound. Low frequencies use the short signed chord estimate. -/

noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.BoundedHop UV.FurtherCurvatureShell
open UV.SectorPlane.WilsonKernel
open scoped Matrix.Norms.L2Operator
namespace UV.RelativeSoft.Chord

variable (D : ChordFrame) {m : ℝ} (hm : 0 < m) (b c : Background) (hs : b.σ = c.σ)

def sensitivity (m σ e : ℝ) :=
  64*m⁻¹ * (2*|e| *liftCost σ 1*|2*Gamma (5/2)/(2*σ)|)

include hm in
theorem sensitivity_nonneg (σ e : ℝ) : 0 ≤ sensitivity m σ e := by
  have h := lift_cost_pos σ 1
  unfold sensitivity
  positivity

set_option maxHeartbeats 1300000

include hs hm

theorem slice_gap {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, ‖b.A x-c.A x‖ ≤ δ)
    (e : ℝ) (k : TorusMode) :
    ‖slice D m b 0 e k - slice D m c 0 e k‖ ≤ sensitivity m b.σ e * δ := by
  have hprop : ‖freeDiracPropagator m (D.mom k)‖ ≤ m⁻¹ := by
    rw [wilson_free_propagator_norm hm]
    apply inv_anti₀ hm
    exact (Real.le_sqrt hm.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  let M := 2*|e| *δ*liftCost b.σ 1*(2*Gamma (5/2)/(2*b.σ))
  have he : (∑ _ : Fin 4, ∑ _ : Fin 4, ∑ _ : Fin 4, m⁻¹*M) ≤ sensitivity m b.σ e * δ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    have h := lift_cost_pos b.σ 1
    have ha := mul_le_mul_of_nonneg_left (le_abs_self (2*Gamma (5/2)/(2*b.σ)))
      (by positivity : 0 ≤ 64*m⁻¹*(2*|e| *δ*liftCost b.σ 1))
    unfold M sensitivity
    linarith
  refine le_trans ?_ he
  unfold slice
  simp only [← Finset.sum_sub_distrib,← smul_sub,← map_sub]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul]
  have h := (embed_exists D i (a,k) (col D b 0 e i j k - col D c 0 e i j k)).choose_spec.1
  exact mul_le_mul ((wilson_matrix_entry_le_opnorm ..).trans hprop)
    (h.trans (column_gap b c hδ hb hs D e i j k)) (norm_nonneg _) (by positivity)

def comparison (m e L : ℝ) (b c : Background) :=
  sensitivity m b.σ e * L +
    (spinCost m 0 * scale b ‖e‖ ^ 15 + spinCost m 0 * scale c ‖e‖ ^ 15)

omit hs in
theorem comparison_nonneg {L : ℝ} (hL : 0 ≤ L) (e : ℝ) : 0 ≤ comparison m e L b c := by
  have ha := sensitivity_nonneg hm b.σ e
  have hc := spin_pos hm 0
  have hx := zero_le_one.trans (scale_one b ‖e‖)
  have hy := zero_le_one.trans (scale_one c ‖e‖)
  unfold comparison
  positivity

theorem total_gap {L w : ℝ} (hL : 0 ≤ L) (hw : 0 < w) (hw' : w ≤ 1)
    (hb : ∀ x, ‖b.A x-c.A x‖ ≤ L*w^6) (e : ℝ) :
    ‖total D m b 0 e-total D m c 0 e‖ ≤
      (sampled_smallness D).choose * comparison m e L b c * w^2 := by
  let f := fun k => ‖slice D m b 0 e k - slice D m c 0 e k‖
  have hx := zero_le_one.trans (scale_one b ‖e‖)
  have hy := zero_le_one.trans (scale_one c ‖e‖)
  have hc := spin_pos hm 0
  have ha := sensitivity_nonneg hm b.σ e
  have h1 k : f k ≤ comparison m e L b c * w^6 := by
    apply (slice_gap D hm b c hs (by positivity) hb e k).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h2 k : f k ≤ comparison m e L b c * normalPacketWeight (D.mom k) := by
    apply (norm_sub_le ..).trans
    apply (add_le_add (slice_bound D b hm 0 ‖e‖ e le_rfl k)
      (slice_bound D c hm 0 ‖e‖ e le_rfl k)).trans
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg ha hL))
      (by unfold normalPacketWeight; positivity)
  have ht := (sampled_smallness D).choose_spec.2 w _ hw hw' (comparison_nonneg hm b c hL e)
    f (fun _ => norm_nonneg _) h1 h2
  rw [total,total,←(slice_sum D b hm 0 e).tsum_sub (slice_sum D c hm 0 e)]
  exact (norm_tsum_le_tsum_norm ht.1).trans ht.2

end UV.RelativeSoft.Chord
import UV.ZeroHeatSmooth
import UV.ContinueTwoBandFourierTrace

/-! Continuity of each marked matrix element along any pointwise
convergent uniformly bounded net of continuous real backgrounds.
Neither the chord nor the periodized lift is shortened. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open UV.WilsonCharge
open scoped Topology ComplexConjugate
namespace UV.BoundedHop

open private generator from UV.WilsonChargePhase
open private form_integrable from UV.ContinueTwoBandFourierTrace

variable {I : Type} {L : Filter I} [L.IsCountablyGenerated]

theorem kernel_pair_limit {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : I → SlabKernel.Bounded X) (H : SlabKernel.Bounded X) {C : ℝ}
    (hb : ∀ i, (K i).bound ≤ C)
    (h : ∀ x y, Tendsto (fun i => (K i).val x y) L (𝓝 (H.val x y)))
    (v w : Lp ℂ 2 μ) :
    Tendsto (fun i => inner ℂ v (SlabKernel.operator μ (K i) w)) L
      (𝓝 (inner ℂ v (SlabKernel.operator μ H w))) := by
  have he (A : SlabKernel.Bounded X) :
      inner ℂ v (SlabKernel.operator μ A w) =
        ∫ p : X × X, (A.val p.1 p.2 * w p.2) * conj (v p.1) ∂μ.prod μ := by
    rw [L2.inner_def,integral_prod _ (form_integrable μ A v w)]
    apply integral_congr_ae
    filter_upwards [SlabKernel.operator_coe μ A w] with x hx
    rw [RCLike.inner_apply,hx,integral_mul_const]
  simp_rw [he]
  have hv := ((Lp.memLp v).integrable (by norm_num)).norm
  have hw := ((Lp.memLp w).integrable (by norm_num)).norm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : X × X => C * (‖v p.1‖ * ‖w p.2‖))
    (.of_forall fun i => (form_integrable μ (K i) v w).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun p => ?_) ((hv.mul_prod hw).const_mul C)
    (ae_of_all _ fun p => ((h p.1 p.2).mul_const _).mul_const _)
  simp only [norm_mul,Complex.norm_conj]
  rw [mul_assoc,mul_comm ‖w p.2‖]
  exact mul_le_mul_of_nonneg_right (((K i).bounded _ _).trans (hb i)) (by positivity)

set_option maxHeartbeats 1200000
local notation "V" => OSFourSpace

variable (G : I → Field) (F : Field) (hb : ∀ i, (G i).M ≤ F.M)
    (h : ∀ x, Tendsto (fun i => (G i).A x) L (𝓝 (F.A x)))

include hb h

open scoped RealInnerProductSpace in
theorem line_limit (x z : V) :
    Tendsto (fun i => line (G i).A x z) L (𝓝 (line F.A x z)) := by
  simp only [line,intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖z‖ * F.M)
    (.of_forall fun i => ?_) (.of_forall fun i => ae_of_all _ fun t => ?_)
    (integrable_const _) (ae_of_all _ fun t => ?_)
  · have hc := (G i).ha
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (((G i).hb _).trans (hb i)) (norm_nonneg _))
  · exact tendsto_const_nhds.inner ℝ (h _)

variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ)

include hs

theorem endpoint_limit (n : ℕ) (e : ℝ) (x y : V) (r c : Fin 4) :
    Tendsto (fun i => entry b (G i) n σ e x y r c) L (𝓝 (entry b F n σ e x y r c)) := by
  have ht := ((uniform_lift_sum b (wider hs)).choose_spec.2 (y-x)).1
  unfold entry
  refine tendsto_tsum_of_dominated_convergence
    (ht.mul_left (F.M^n * liftCost σ n)) (fun w => ?_) (.of_forall fun i w => ?_)
  · simp only [phase_marks]
    exact ((show Continuous (phaseMark n e) by unfold phaseMark generator; fun_prop).continuousAt.tendsto.comp
      (line_limit G F hb h x ((w:V)+(y-x))).neg).mul_const _
  · exact mark_estimate hs F.hm (fun x => ((G i).hb x).trans (hb i)) n e x _ r c

theorem marked_limit (n : ℕ) (e : ℝ) (v w : SpinSpace b) :
    Tendsto (fun i => inner ℂ v (jetOp b hs (G i) n e w)) L
      (𝓝 (inner ℂ v (jetOp b hs F n e w))) :=
  kernel_pair_limit (spinVolume b) (fun i => kernel b hs (G i) n e) (kernel b hs F n e)
    (C:=F.M ^ n * cost b hs n)
    (fun i => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (G i).hm (hb i) n)
      (cost_nonneg b hs n))
    (fun x y => endpoint_limit G F hb h b hs n e x.1 y.1 x.2 y.2) v w

end UV.BoundedHop
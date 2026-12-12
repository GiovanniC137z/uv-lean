import UV.ChordFinishWord

/-! Absolute sums on the original Berezin and Wick labels. The momentum
constraints eliminate labels bijectively on the nonzero summands. -/
noncomputable section
open Classical MeasureTheory Real Set Finset UV.SectorPlane
open scoped ENNReal Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def relativeRouted (m σ r : ℝ) (z : G.Modes b) :=
  if D.conserved z.1 then (D.externalFactor r:ℂ)*D.routing.termAtWidths m 0 σ r z else 0

theorem relative_eliminate (m r : ℝ) {σ : ℝ} (hs : 0<σ) :
    (∑' y,ENNReal.ofReal ‖D.relativeWord m σ r y‖) =
      ∑' z,ENNReal.ofReal ‖D.relativeRouted m σ r z‖ := by
  let F := fun y => ENNReal.ofReal ‖D.relativeWord m σ r y‖
  let H := fun z => ENNReal.ofReal ‖D.relativeRouted m σ r z‖
  have lift (z : {z : G.Modes b // D.conserved z.1}) :
      F ((D.selected_modes z).val)=H z.val := by
    unfold F H
    rw [D.relative_word_read hs m r _ (D.selected_modes z).property,relativeRouted,if_pos z.property]
    exact congrArg (fun y => ENNReal.ofReal ‖(D.externalFactor r:ℂ)*D.routing.termAtWidths m 0 σ r y‖)
      (D.free_lift _)
  have restrictL := tsum_subtype_eq_of_support_subset (f:=F) (s:={y | D.allowed y}) (by
    intro y hy
    by_contra hn
    change ¬D.allowed y at hn
    exact hy (by simp [F,relativeWord,hn]))
  have restrictR := tsum_subtype_eq_of_support_subset (f:=H) (s:={z | D.conserved z.1}) (by
    intro z hz
    by_contra hn
    change ¬D.conserved z.1 at hn
    exact hz (by simp [H,relativeRouted,hn]))
  exact restrictL.symm.trans (((D.selected_modes.tsum_eq (fun y => F y.val)).symm.trans (tsum_congr lift)).trans restrictR)

theorem relative_routed_le {r : ℝ} (hr : 0≤r) (m σ : ℝ) (z : G.Modes b) :
    ‖D.relativeRouted m σ r z‖ ≤ ‖D.routing.termAtWidths m 0 σ r z‖ := by
  unfold relativeRouted; split
  · rw [norm_mul,Complex.norm_real,externalFactor,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sum_nonneg fun _ _ => norm_nonneg _))
  · simp

theorem relative_full_sum {m σ r : ℝ} (hm : 0<m) (hs : 0<σ) (hr : 0<r) :
    Summable (fun y => ‖D.relativeWord m σ r y‖) ∧
    (∑' y, ‖D.relativeWord m σ r y‖) = ∑' z, ‖D.relativeRouted m σ r z‖ := by
  obtain ⟨_,_,bd⟩ := routed_graph_absolute_at_widths (fun _ => 0) b hm G
  have S := (bd D.routing σ r hs hr).1.of_nonneg_of_le (fun _ => norm_nonneg _) (D.relative_routed_le hr.le m σ)
  have finite := D.relative_eliminate m r hs ▸ S.tsum_ofReal_ne_top
  have T := ENNReal.summable_toReal finite
  have T' : Summable (fun y => ‖D.relativeWord m σ r y‖) :=
    by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using T
  exact ⟨T',by simpa only [←ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) T',
    ←ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) S,ENNReal.toReal_ofReal (tsum_nonneg (fun _ => norm_nonneg _))]
    using congrArg ENNReal.toReal (D.relative_eliminate m r hs)⟩

theorem relative_integrated {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SFinite μ] {m κ α : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hα : 0 < α) (r : Y → ℝ)
    (hr : Measurable r) (hp : ∀ y, 0 < r y) (hr1 : ∀ y, r y ≤ 1)
    (moment : Integrable (fun y => (r y)^(-(2*α*G.cycles+2*G.photons))) μ) :
    Integrable (fun y => ∑' z, ‖D.relativeWord m (sqrt (κ*(r y)^α)) (r y) z‖) μ := by
  let s := fun y => sqrt (κ*(r y)^α)
  have hs : Measurable s := continuous_sqrt.measurable.comp (measurable_const.mul (hr.pow_const α))
  have hsp (y) : 0 < s y := sqrt_pos.mpr (mul_pos hκ (rpow_pos_of_pos (hp y) α))
  have h := relative_chord_shared_depth μ D.routing hm hκ hα r hr hp hr1 moment
  let F := fun y (z : G.Modes b) => D.relativeRouted m (s y) (r y) z
  have meas z : Measurable (fun y => F y z) := by
    unfold F relativeRouted
    by_cases t : D.conserved z.1
    · simp only [if_pos t]
      exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hr.neg.mul_const _))).mul
        (routed_term_widths_param D.routing hm (w:=fun _ => 0) measurable_const hs hsp hr z)
    · simp [t]
  have joint : Measurable (fun p : Y × G.Modes b => F p.1 p.2) := measurable_from_prod_countable_left meas
  have g := h.norm.mono' joint.aestronglyMeasurable
    (ae_of_all _ fun p => D.relative_routed_le (hp p.1).le m (s p.1) p.2)
  apply g.norm.integral_prod_left.congr
  filter_upwards [g.prod_right_ae] with y hy
  rw [(D.relative_full_sum hm (hsp y) (hp y)).2]
  simpa only [F,s,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using integral_countable' hy.norm

end UV.HeatLinkMarks.ChordGraph

namespace UV.HeatLinkMarks.ElectricOrders.Pattern
variable {b : NormalReciprocalBasis} (p : Pattern b)

def relativeTerm (m σ r : ℝ) (y : ChordGraph.WordModes p.topology b) :=
  p.scalar*p.graph.relativeWord m σ r y

/-- Every original finite labelled pattern, including the signs of the
permutations, all Taylor multiplicities and the fixed boundary covariances.
A single inverse moment suffices, with no factorization of radial visits. -/
theorem relative_absolute {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SFinite μ] {m κ α : ℝ} (hm : 0<m) (hκ : 0<κ) (hα : 0<α) (r : Y → ℝ)
    (hr : Measurable r) (hp : ∀ y, 0<r y) (hr1 : ∀ y, r y ≤ 1)
    (moment : Integrable (fun y => (r y)^(-(2*α*p.topology.cycles+2*p.topology.photons))) μ) :
    (∀ y, Summable (fun z => ‖p.relativeTerm m (sqrt (κ*(r y)^α)) (r y) z‖)) ∧
    Integrable (fun y => ∑' z, ‖p.relativeTerm m (sqrt (κ*(r y)^α)) (r y) z‖) μ := by
  simp only [relativeTerm,norm_mul,tsum_mul_left]
  exact ⟨fun y => (p.graph.relative_full_sum hm
    (sqrt_pos.mpr (mul_pos hκ (rpow_pos_of_pos (hp y) α))) (hp y)).1.mul_left _,
    (p.graph.relative_integrated μ hm hκ hα r hr hp hr1 moment).const_mul _⟩

end UV.HeatLinkMarks.ElectricOrders.Pattern

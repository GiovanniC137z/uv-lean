import UV.OrderedMaxwellBalance
import UV.ContinueOrderedCurrentGaussianCharge

/-! Pointwise conservation does not change the majorants. The constant at
fixed mark count is uniform even in momentum-dependent unit directions. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped ComplexConjugate
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (s t : E → OrderedGraphVertices n) (B : WilsonIncidenceBasis (groundedNetworkIncidence s t).row)
    (kind : E → OrderedPhotonKind)

def joint (r : OrderedGraphProbe n) (m σ g a : ℝ) (k : OSFourSpace)
    (N : OrderedGraphVertices n → ℕ) (z : OrderedGraphHops N × (B.Chord → OSFourSpace)) : ℂ :=
  let P := fun v => returnPath (z.1 v)
  (∏ v, orderedHopLogWord m σ g (fun _ _ _ => 0) (z.1 v)) *
    (r.factor P a k * orderedGraphSewing s t B kind P a (r.injection (-k)) z.2)

private theorem factor_neg (r : OrderedGraphProbe n) (P : OrderedGraphVertices n → OrderedTwoBandPath)
    (a : ℝ) (k : OSFourSpace) : r.factor P a (-k) = conj (r.factor P a k) := by
  have he : (orderedPhotonChart (-k)).2 = -(orderedPhotonChart k).2 := by ext j; simp
  cases r
  · simp [OrderedGraphProbe.factor]
  · simp only [OrderedGraphProbe.factor,he,norm_neg,ordered_photon_chart_time,PiLp.neg_apply,
      map_mul,Complex.conj_ofReal,←spatial_current_opposite]

theorem joint_norm (r : OrderedGraphProbe n) (m σ g a : ℝ) (k : OSFourSpace)
    (N : OrderedGraphVertices n → ℕ) (z : OrderedGraphHops N × (B.Chord → OSFourSpace)) :
    ‖joint s t B kind r m σ g a k N z‖ =
    ‖orderedJointGraph s t B kind r (fun _ _ _ _ => 0) m σ g a (-k) z‖ := by
  simp only [joint,orderedJointGraph,norm_mul,factor_neg,RCLike.norm_conj]

theorem joint_measurable (r : OrderedGraphProbe n) (m σ g a : ℝ) (k : OSFourSpace)
    (N : OrderedGraphVertices n → ℕ) : Measurable (joint s t B kind r m σ g a k N) := by
  let X := OrderedGraphHops N × (B.Chord → OSFourSpace)
  let D := fun (v : OrderedGraphVertices n) (z : X) => z.1 v
  have hd (v : OrderedGraphVertices n) : Measurable (D v) := (measurable_pi_apply v).comp measurable_fst
  have he (e : E) : Measurable (fun z : X => orderedPhotonChart (B.flow (r.injection (-k)) z.2 e)) :=
    orderedPhotonChart.measurable.comp ((B.measurable_flow _ _).comp measurable_snd)
  apply (measurable_prod _ (fun v _ => (orderedHop_log_word_measurable m σ g
    (φ := fun _ _ _ => 0) (fun _ _ => measurable_const)).comp (hd v))).mul
  apply Measurable.mul
  · exact (r.measurable_return_factor a k (N := N)).comp measurable_fst
  · apply measurable_prod
    intro e _
    have hu := (ordered_sewn_return_measurable
      (n₁ := N (s e)) (n₂ := N (t e)) (kind e) a).comp (((hd (s e)).prodMk (hd (t e))).prodMk (he e))
    exact hu

/-- Vacuum and two-point estimates after normalization by volume. The
majorant depends on the number of marks but not their polarizations.
In particular a momentum-dependent transverse frame is allowed. -/
theorem all_paths (M : ℕ) {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0<a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : OSFourSpace) (r : OrderedGraphProbe n),
      r.degree (Fintype.card E) = M →
      let F := joint s t B kind r m σ g a k
      (∀ N, Integrable (F N)) ∧ Summable (fun N => ∫ z, ‖F N z‖) ∧
      (∑' N, ∫ z, ‖F N z‖) ≤ r.soft k * C ∧
      ‖∑' N, ∫ z, F N z‖ ≤ r.soft k * C := by
  let φ := fun (_ : OrderedGraphVertices n) (j : ℕ) => (fun _ _ _ => 0 : OrderedHopPhases j)
  have hφ : ∀ v j i s, Measurable (φ v j i s) := fun _ _ _ _ => measurable_const
  let H := fun N : OrderedGraphVertices n → ℕ =>
    (∏ v, ∫ x, orderedVertexLogCost M m σ g (φ v (N v)) x) *
      ∏ c : B.Chord, ∫ x, (kind c).envelope a x
  have hn N : 0 ≤ H N := mul_nonneg (prod_nonneg fun _ _ => integral_nonneg fun _ =>
    ordered_vertex_log_cost_nonneg _ _ _ _ _ _) (prod_nonneg fun _ _ => integral_nonneg fun _ => OrderedPhotonKind.nonneg _ _ _)
  have hs : Summable H := (wilson_summable_independent_lengths
    (g := fun v j => ∫ d, orderedVertexLogCost M m σ g (φ v j) d)
    (fun _ _ => integral_nonneg fun _ => ordered_vertex_log_cost_nonneg _ _ _ _ _ _)
    (fun v => (orderedVertexCost_log_summable hσ hg M (φ v) (hφ v)).2)).mul_right _
  refine ⟨∑' N, H N,tsum_nonneg hn,?_⟩
  intro k r hr F
  have hsoft : r.soft (-k) = r.soft k := by
    have he : (orderedPhotonChart (-k)).2 = -(orderedPhotonChart k).2 := by ext j; simp
    cases r <;> simp [OrderedGraphProbe.soft,he]
  have hi N := ordered_joint_graph_integral s t B kind r (N := N) φ hφ hσ hg ha (-k)
  have hb N : (∫ z, ‖F N z‖) ≤ r.soft k * H N := by
    simp only [F,joint_norm]
    simpa only [orderedGraphMass,hr,hsoft,H] using (hi N).2
  have hsum := (hs.mul_left (r.soft k)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb
  have hle := (hsum.tsum_le_tsum hb (hs.mul_left (r.soft k))).trans_eq (tsum_mul_left ..)
  have hf := hsum.of_nonneg_of_le (fun N => norm_nonneg (∫ z, F N z)) (fun _ => norm_integral_le_integral_norm _)
  refine ⟨fun N => ?_,hsum,hle,(norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum (fun _ => norm_integral_le_integral_norm _) hsum).trans hle)⟩
  exact (hi N).1.norm.mono' (joint_measurable s t B kind r m σ g a k N).aestronglyMeasurable
    (ae_of_all _ fun z => (joint_norm s t B kind r m σ g a k N z).le)

end UV.OrderedMaxwell

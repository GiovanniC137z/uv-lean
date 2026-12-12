import UV.CommonSinkVertices

/-! Common-sink corollary. No cutoff on any photon edge, no lower
bound on a transfer and no integration over external data. -/
noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.SectorPlane
namespace UV.CommonSink.Data
variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq E] {n : ℕ}
  (G : Data E X n) (R : WilsonIncidenceBasis (Row G.s G.d))

theorem weight_bound {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Chart R, ‖G.weight R a m e z‖ ≤
      M * ∏ i, cost G.s G.d a G.left G.right (R.flow G.offset z) i := by
  choose C hC H using fun v => polarizedLogVertex_each_leg (Fin.pos (G.first v)) ha hm
  let c : Option (Fin n) → ℝ := fun v => v.elim 1 (fun j => C j * |e|^(G.r j))
  have hc (v) : 0 ≤ c v := by
    cases v with
    | none => exact zero_le_one
    | some j => exact mul_nonneg (hC j) (by positivity)
  refine ⟨(∏ v,c v) * ∏ x,leg a (G.ext x) (G.p x),
    mul_nonneg (Finset.prod_nonneg fun v _ => hc v)
      (Finset.prod_nonneg fun _ _ => leg_nonneg ..),fun z => ?_⟩
  let q := R.flow G.offset z
  have hv (v) : ‖G.vertex a m e q v‖ ≤ c v * G.product a q v := by
    cases v with
    | none =>
      have hp : 0 ≤ G.product a q none :=
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => leg_nonneg ..)
          (Finset.prod_nonneg fun _ _ => leg_nonneg ..)) (Finset.prod_nonneg fun _ _ => leg_nonneg ..)
      change ‖(G.product a q none : ℂ)‖ ≤ 1 * _
      rw [Complex.norm_real,Real.norm_of_nonneg hp,one_mul]
    | some v =>
      rw [← G.product_closed]
      exact H v e (G.first v) (G.pol v) _ (G.conserve R z v)
  have ht := Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => norm_nonneg _) (fun v _ => hv v)
  simp only [product,Finset.prod_mul_distrib,Finset.prod_fiberwise] at ht
  simp only [weight,norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs,cost,Finset.prod_mul_distrib]
  apply (mul_le_mul_of_nonneg_left ht (Finset.prod_nonneg fun i _ =>
    abs_nonneg (barePhoton (G.left i) (G.right i) (q i)))).trans_eq
  dsimp only [q]
  ring

/-- A witness for the connectedness of every deletion, using only the
surviving edge labels in the oriented multigraph. -/
structure Bridgeless (G : Data E X n) where
  base : SimpleGraph (Option (Fin n))
  conn : base.Connected
  cover : NetworkOrientationCovers base G.s G.d
  del : E → SimpleGraph (Option (Fin n))
  connected : ∀ i, (del i).Connected
  covers : ∀ i, NetworkOrientationCovers (del i)
    (fun j : {j : E // j ≠ i} => G.s j) (fun j => G.d j)

omit [DecidableEq E] in
theorem routing_exists (N : G.Bridgeless) :
    Nonempty (WilsonIncidenceBasis (Row G.s G.d)) :=
  wilson_connected_routing_exists N.base _ _ N.conn N.cover

theorem weight_integrable (N : G.Bridgeless) {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ) :
    Integrable (G.weight R a m e) := by
  obtain ⟨B,D,hd⟩ := two_bases G.s G.d (wilson_incidence_spans N.base _ _ N.conn N.cover)
    (fun i => wilson_incidence_nonbridge _ _ i _ (N.connected i) (N.covers i))
  obtain ⟨F,hF,h⟩ := majorant B D R hd G.offset ha G.left G.right
  obtain ⟨M,hM,hb⟩ := G.weight_bound R ha hm e
  apply (hF.const_mul M).mono' (G.measurable_weight R ha hm e).aestronglyMeasurable
  exact ae_of_all _ fun z => (hb z).trans (mul_le_mul_of_nonneg_left (h z) hM)

theorem nonzero_ae (N : G.Bridgeless) :
    ∀ᵐ z : Chart R, ∀ i, R.flow G.offset z i ≠ 0 := by
  filter_upwards [WilsonIncidenceBasis.ordered_flow_spatial_ne_zero G.s G.d R
    (fun j => N.del j) (fun j => N.connected j) (fun j => N.covers j) G.offset] with z hz
  intro i hi
  apply hz i
  ext j
  rw [ordered_photon_chart_space,hi]
  rfl

/-- Any finite contact routing on the open chains is allowed. The
fixed readouts on the root already appear in the weight, exactly once.
The source specializes the charged width σ to the same height a. -/
theorem common_sink (N : G.Bridgeless) {a m σ : ℝ} (ha : 0<a) (hm : 0<m) (hσ : 0<σ) (e : ℝ)
    {V : Type} [Fintype V] [Nonempty V] (l : V → ℕ) (r : (j : V) → Fin (l j) → ℕ)
    (W : (j : V) → OpenHeatRoute (Chart R) (r j)) (φ ψ : V → WilsonPacket) :
    Integrable (wilsonJointFactors (G.weight R a m e) (fun j z k =>
      wilsonPacketPair (φ j) (ψ j) k ((W j).total z) ((W j).word m σ z k))) := by
  obtain ⟨_,_,H⟩ := open_heat_chains_sewing (Z:=Chart R) l r hm hσ
  exact (H volume _ (G.measurable_weight R ha hm e) (G.weight_integrable R N ha hm e) W φ ψ).1
end UV.CommonSink.Data

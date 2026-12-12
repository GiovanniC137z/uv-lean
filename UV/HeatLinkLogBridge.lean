import UV.HeatLinkLogEnvelope

/-! Mass normalization from the polarized logarithmic derivative.
The cyclic rotation takes place only on the momentum-conserving plane.
The soft estimate itself was proved before imposing conservation. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator Topology
namespace UV.HeatLinkMarks.Log
open Soft
local instance logBridgeMeas : MeasurableSpace DiracMatrix := borel _
local instance logBridgeBorel : BorelSpace DiracMatrix := ⟨rfl⟩
variable {r : ℕ} {σ m v : ℝ}

def polarized (i : Fin r) (σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (v : ℝ) :=
  mul p (marked i σ u p) (massJet v σ u p)

theorem polarized_dom (i : Fin r) (hσ : 0<σ) (hm : 0<m)
    (u : Fin r → UnitVector K) (p : Q r) :
    Dom m (fun x => x⁻¹) (polarized i σ u p) := by
  simpa only [one_mul,polarized] using dom_mul hm hσ u p (dom_marked i hσ u p m)

theorem polarized_integrable (i : Fin r) (hσ : 0<σ) (hv : 0<v)
    (u : Fin r → UnitVector K) (p : Q r) (T : J r) :
    Integrable (polarized i σ u p v T) := by
  obtain ⟨g,hg,_,H⟩ := polarized_dom i hσ hv u p T
  exact (hg.mul_const v⁻¹).mono' (H v le_rfl).1.aestronglyMeasurable (ae_of_all _ (H v le_rfl).2)

/-- The integrated trace of the differentiated log, with one selected
source mark and every distribution of the remaining marks. -/
def logTrace (i : Fin r) (σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (x : ℝ) :=
  ∫ k,(polarized i σ u p x Finset.univ k).trace

theorem logTrace_zero (i : Fin r) (hσ : 0<σ) (u : Fin r → UnitVector K) (p : Q r) :
    Tendsto (logTrace i σ u p) atTop (𝓝 0) := by
  obtain ⟨g,hg,_,H⟩ := dom_trace (polarized_dom i hσ zero_lt_one u p) Finset.univ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun v : ℝ => (∫ k,g k)*v⁻¹)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with v hv
    rw [←integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (H v hv).1.norm (hg.mul_const _) (H v hv).2)
  · simpa using (tendsto_const_nhds (x := ∫ k,g k)).mul
      (tendsto_inv_atTop_zero (𝕜:=ℝ))

private theorem trace_deriv (i : Fin r) (hσ : 0<σ) (hv : 0<v)
    (u : Fin r → UnitVector K) (p : Q r) :
    HasDerivAt (logTrace i σ u p)
      (∫ k, -(mul p (polarized i σ u p v) (massJet v σ u p) Finset.univ k).trace) v := by
  let m := v/2
  have hm : 0<m := half_pos hv
  have hv' : m<v := half_lt_self hv
  let A := polarized i σ u p
  let F := fun x k => (A x Finset.univ k).trace
  let D := fun x k => -(mul p (A x) (massJet x σ u p) Finset.univ k).trace
  have ha := polarized_dom i hσ hm u p
  obtain ⟨_,_,_,H⟩ := dom_trace ha Finset.univ
  obtain ⟨g,hg,h0,G⟩ := dom_trace (dom_mul hm hσ u p ha) Finset.univ
  have ball (x : ℝ) (hx : x∈Metric.ball v m) : m≤x := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    unfold m at *
    linarith
  have hd (k : K) (x : ℝ) (hx : x∈Metric.ball v m) :
      ‖D x k‖ ≤ g k*(m⁻¹*m⁻¹) := by
    dsimp only [D]
    rw [norm_neg]
    apply ((G x (ball x hx)).2 k).trans
    apply mul_le_mul_of_nonneg_left _ (h0 k)
    have he := inv_anti₀ hm (ball x hx)
    have hp := hm.trans_le (ball x hx)
    exact mul_le_mul he he (by positivity) (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := v)
    (F := F) (F' := D) (bound := fun k => g k*(m⁻¹*m⁻¹)) hm
    ((eventually_ge_nhds hv').mono fun x hx => (H x hx).1.aestronglyMeasurable)
    (H v hv'.le).1 (G v hv'.le).1.neg.aestronglyMeasurable
    (ae_of_all _ hd) (hg.mul_const _) (ae_of_all _ fun k x hx =>
      marked_log_mass_derivative i (hm.trans_le (ball x hx)) hσ u p k)).2

/-- Cyclic rotation of the last inverse gives the complete differentiated
resolvent, with the sign fixed by the commutator identity. -/
theorem logTrace_mass (i : Fin r) (hσ : 0<σ) (hv : 0<v)
    (u : Fin r → UnitVector K) (p : Q r) (hp : (∑ j,p j)=0) :
    HasDerivAt (logTrace i σ u p) (∫ k,massJet v σ u p Finset.univ k).trace v := by
  have ht : (Finset.univ : J r).Nonempty := ⟨i,Finset.mem_univ _⟩
  have h := trace_deriv i hσ hv u p
  have hg (S) : ∃ C, Cap false C (massJet v σ u p S) := by
    obtain ⟨C,_,H⟩ := mass_cap hv hσ u p S
    exact ⟨_,H v le_rfl⟩
  rw [integral_neg,cyclic_integral p hp _ _ (polarized_integrable i hσ hv u p) hg] at h
  simp only [polarized,inverse_comm i hv hσ u p,Matrix.trace_neg,integral_neg,neg_neg] at h
  let L := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  have he : (∫ k,(massJet v σ u p Finset.univ k).trace) = (∫ k,massJet v σ u p Finset.univ k).trace :=
    L.integral_comp_comm (jet_cap hv hσ u p _ ht).2
  rw [←he]
  exact h

/-- Proof of the mass primitive for the mixed charged logarithm. This
does not assume the primitive identity or differentiated convergence. -/
theorem logTrace_eq_mass (i : Fin r) (hσ : 0<σ) (hm : 0<m)
    (u : Fin r → UnitVector K) (p : Q r) (hp : (∑ j,p j)=0) :
    -logTrace i σ u p m = (∫ v in Ioi m, ∫ k,jetDensity m σ u p v k).trace := by
  obtain ⟨_,_,H⟩ := integrated_massJet_soft (Nat.zero_lt_of_lt i.isLt) hm hσ
  let L := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  let F := fun v => ∫ k,jetDensity m σ u p v k
  have hi : IntegrableOn F (Ioi m) := (H u p).1.integral_prod_left
  have hd (v) (hv : v∈Ici m) : HasDerivAt (logTrace i σ u p) (L (F v)) v := by
    have h : m≤v := hv
    simp only [F,jetDensity,max_eq_right h]
    exact logTrace_mass i hσ (hm.trans_le h) u p hp
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd (L.integrable_comp hi) (logTrace_zero i hσ u p)
  rw [zero_sub] at he
  exact he.symm.trans (L.integral_comp_comm hi)

end UV.HeatLinkMarks.Log

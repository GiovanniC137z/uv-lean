import UV.RelativeChordGraphs
import UV.HeatLinkInternalWeights
import UV.RelativeChordHessianLimit
import UV.ContinueHeatMaxwellNativeTrace

/-! Two equal-polarization external probes on the relative Wilson chord.
Their transfers are opposite. Both charged lines use the undamped massive
Dirac inverse, while each contact uses the same positive heat width. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator Topology
local instance relativeChordSoftGraphMeasurable : MeasurableSpace DiracMatrix := borel _
local instance relativeChordSoftGraphBorel : BorelSpace DiracMatrix := ⟨rfl⟩

def transferVertex {n : ℕ} (u : ConeUnitDirection) (c : ℝ) (a : Fin (n+1) → ℝ) (p : OSFourSpace) : Vertex n :=
  ⟨fun _ => lockedUnit u,fun i => a i • p,c • p⟩

/-- Positive-logarithm convention: the direct two-mark contact minus
the trace of the two one-mark insertions. The real charge appears once
at each of the two differentiated external slots. -/
def relativePolarization (m σ e : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) : ℝ :=
  let A := (transferVertex u 0 (fun _ : Fin 1 => 1) p).blockAtWidths m 0 σ k
  let B := (transferVertex u 1 (fun _ : Fin 1 => -1) p).blockAtWidths m 0 σ k
  let C := (transferVertex u 0 ![1,-1] p).blockAtWidths m 0 σ k
  e^2*(C.trace-(A*B).trace).re

private theorem transfer_cont {σ : ℝ} (hs : 0<σ) {n : ℕ} (u : ConeUnitDirection) (c : ℝ) (a : Fin (n+1) → ℝ) :
    Continuous (fun z : OSFourSpace×OSFourSpace => (transferVertex u c a z.1).contact σ z.2) := by
  obtain ⟨K,_,H⟩ := marked_decay n 0
  let G := fun (z : OSFourSpace×OSFourSpace) (t : Fin (n+1) → ℝ) =>
    mark σ (fun _ : Fin (n+1) => lockedUnit u) (z.2+(c • z.1+∑ i,t i • (a i • z.1)))
  change Continuous (fun z => ∫ t,G z t ∂twoBandPathFractions (n+1))
  apply continuous_of_dominated (bound:=fun _ => K*σ^n)
  · intro z
    exact (mark_continuous σ _).measurable.comp (by fun_prop) |>.aestronglyMeasurable
  · intro z; exact ae_of_all _ (fun t => by simpa only [G,pow_zero,one_mul] using H σ hs _ _)
  · exact integrable_const _
  · exact ae_of_all _ (fun t => (mark_continuous σ _).comp (by fun_prop))

private theorem block_cont {m σ : ℝ} (hm : 0<m) (hs : 0<σ) {n : ℕ} (u : ConeUnitDirection)
    (c : ℝ) (a : Fin (n+1) → ℝ) :
    Continuous (fun z : OSFourSpace×OSFourSpace => (transferVertex u c a z.1).blockAtWidths m 0 σ z.2) := by
  simp only [Vertex.blockAtWidths,relative_chord_free_leg hm]
  apply Continuous.mul _ (transfer_cont hs u c a)
  have hc : Continuous (freeDiracPropagator m) := by
    have hn (k : OSFourSpace) : freeDiracNumerator m k= -compressedCliffordVertex k+(m:ℂ) • 1 := by
      simp [freeDiracNumerator,compressedCliffordVertex,neg_smul]
    unfold freeDiracPropagator
    simp_rw [hn]
    apply Continuous.smul
    · apply Continuous.inv₀ (by fun_prop)
      intro x; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact compressedCliffordVertex.continuous.neg.add continuous_const
  exact hc.comp (continuous_snd.add (continuous_const.smul continuous_fst))

theorem relative_chord_polarization_continuous {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ) (u : ConeUnitDirection) :
    Continuous (Function.uncurry (relativePolarization m σ e u)) := by
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  apply Continuous.sub
  · exact tr.continuous.comp (block_cont hm hs u 0 ![1,-1])
  · exact tr.continuous.comp ((block_cont hm hs u 0 (fun _ : Fin 1 => 1)).mul (block_cont hm hs u 1 (fun _ : Fin 1 => -1)))

private theorem transfer_budget {m σ : ℝ} (hm : 0<m) (hs : 0<σ) {n : ℕ} (u : ConeUnitDirection)
    (c : ℝ) (a : Fin (n+1) → ℝ) {R : ℝ} (hR : 0≤R) :
    ∃ B : ℝ, 0≤B ∧ ∀ p k : OSFourSpace, ‖p‖≤R →
      ‖(transferVertex u c a p).blockAtWidths m 0 σ k‖≤B*normalPacketWeight k := by
  obtain ⟨K,hK,H⟩ := charged_contact_moment_all_widths n 6
  let L := 1+‖c‖*R+∑ i,‖a i‖*R
  have hwidth : 0<min σ 1 := lt_min hs zero_lt_one
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨m⁻¹*(K*σ^n*((min σ 1)^6)⁻¹*L^6),by positivity,?_⟩
  intro p k hp
  let v := transferVertex u c a p
  have size : v.transferSize≤L := by
    simp only [v,transferVertex,Vertex.transferSize,norm_smul,L]
    gcongr
  have size0 : 0≤v.transferSize := by unfold Vertex.transferSize; positivity
  have cost := (H v σ hs k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ size0 size 6) (by positivity))
  have loc : ‖v.contact σ k‖≤(K*σ^n*((min σ 1)^6)⁻¹*L^6)*normalPacketWeight k := by
    rw [normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]; exact cost
  exact (norm_mul_le ..).trans ((mul_le_mul (propagator_norm hm 0 _) loc (norm_nonneg _) (inv_pos.mpr hm).le).trans_eq (by ring))

/-- One integrable unshifted envelope controls both graphs on every
bounded transfer ball, including the massless external soft limit. -/
theorem relative_chord_polarization_bound {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ)
    (u : ConeUnitDirection) {R : ℝ} (hR : 0≤R) :
    ∃ C : ℝ, 0≤C ∧ ∀ p k, ‖p‖≤R → ‖relativePolarization m σ e u p k‖≤C*normalPacketWeight k := by
  obtain ⟨A,hA,f⟩ := transfer_budget hm hs u 0 (fun _ : Fin 1 => 1) hR
  obtain ⟨B,hB,g⟩ := transfer_budget hm hs u 1 (fun _ : Fin 1 => -1) hR
  obtain ⟨D,hD,h⟩ := transfer_budget hm hs u 0 ![1,-1] hR
  refine ⟨e^2*4*(D+B*A),by positivity,?_⟩
  intro p k hp
  have w : normalPacketWeight k≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))
  have g0 := (g p k hp).trans (mul_le_of_le_one_right hB w)
  have product := (norm_mul_le ..).trans (mul_le_mul (f p k hp) g0 (norm_nonneg _) (by unfold normalPacketWeight; positivity))
  rw [relativePolarization,norm_mul,Real.norm_of_nonneg (sq_nonneg e)]
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_sub_le ..)) (sq_nonneg e)).trans
  have tr (M : DiracMatrix) {z : ℝ} (hh : ‖M‖≤z) := (wilson_trace_le_opnorm M).trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4))
  exact (mul_le_mul_of_nonneg_left (add_le_add (tr _ (h p k hp)) (tr _ product)) (sq_nonneg e)).trans_eq (by ring)

end UV.RelativeSoft

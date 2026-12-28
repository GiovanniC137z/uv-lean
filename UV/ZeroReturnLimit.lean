import UV.ZeroReturnCut

/-! Remove both cutoffs by an integrable packet envelope for the two separate terms, before subtracting the disconnected response. -/

noncomputable section
open Matrix Filter UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.RelativeSoft.FlatPhoton
open scoped Matrix.Norms.L2Operator Topology Classical
namespace UV.ThermalTrace

set_option maxHeartbeats 1800000
local notation "V" => OSFourSpace
variable {D : ChordFrame} (C : CarrierCircle D) (n : ℕ) (s : Bool)
  (u : ConeUnitDirection) (hu : C.u = lockedUnit u) {σ : ℝ} (hs : 0 < σ) (m : ℝ)
local notation "Γ" => NormalReciprocalLattice D.reciprocal

variable (pack : Summable (fun k => normalPacketWeight (D.mom k)))

include hs pack in
theorem cutoff_limit {m : ℝ} (hm : 0<m) (i : Beam) :
    Tendsto (fun q => (∑' k, cutoff C n u q m σ i k).re) atTop
      (𝓝 (∑' k,thermalResponse m σ u (beams C n i) (D.mom k))) := by
  let p : V := beams C n i
  obtain ⟨A,_,hA⟩ := response_pair_bound hm hs u (norm_nonneg p)
  let f := fun k => contactTerm m σ u p (D.mom k) - bubbleTerm m σ u p (D.mom k)
  have hb (k) : ‖f k‖ ≤ A * normalPacketWeight (D.mom k) :=
    (norm_sub_le ..).trans (hA _ _ le_rfl)
  have hf : Summable f := Summable.of_norm_bounded (pack.mul_left A) hb
  have ht : Tendsto (fun q => ∑' k, cutoff C n u q m σ i k) atTop (𝓝 (∑' k, f k)) := by
    refine tendsto_tsum_of_dominated_convergence (pack.mul_left A) (fun k => ?_)
      (.of_forall fun q k => ?_)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({k,nextMode C n i k} : Finset TorusMode)] with q hq
      have hk : k ∈ q := hq (by simp)
      have hj : nextMode C n i k ∈ q := hq (by simp)
      simp only [cutoff,hk,hj,if_true,f,p]
    · have h := hA p (D.mom k) le_rfl
      unfold cutoff
      split
      · split
        · exact hb k
        · rw [sub_zero]
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
      · rw [norm_zero]
        exact (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h
  rw [show (∑' k,thermalResponse m σ u (beams C n i) (D.mom k)) = (∑' k,f k).re from
    (Complex.re_tsum hf).symm]
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

include hs hu pack in
theorem real_response_limit {m : ℝ} (hm : 0<m) :
    Tendsto (fun q => (responseTrace D q (fun _ => C.u) (beams C n) (weights s) m σ).re)
      atTop (𝓝 (∑ i : Beam, 1/4 * ∑' k,thermalResponse m σ u (beams C n i) (D.mom k))) := by
  simp_rw [cut_trace C n s u hu hs,Complex.re_sum]
  apply tendsto_finset_sum
  intro i _
  simpa using (cutoff_limit C n u hs pack hm i).const_mul (1/4:ℝ)

end UV.ThermalTrace
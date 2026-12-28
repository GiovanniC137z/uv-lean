import UV.ZeroBoxPhoton

/-! Fix the explicit envelope from the two-tree estimate before varying the external injection. This lets the continuous majorant be used for moving meshes as well. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open Real CTPhoton UV.SectorPlane.CTPacketGraph
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a) (hδ : 0<δ)

def W (v a : ℝ) (q : V) := price v a a ^ 2 * ctEnvelope 2 a q

def K (v a δ : ℝ) := price v a a ^ 2*(1+(δ⁻¹)^2)

theorem W_nn (v a : ℝ) (q : V) : 0 ≤ W v a q :=
  mul_nonneg (sq_nonneg _) (ct_envelope_nonneg _ _ _)

theorem K_nn (v a δ : ℝ) : 0 ≤ K v a δ := by unfold K;positivity

include ha in
theorem W_int (v : ℝ) : Integrable (W v a) :=
  (ct_envelope_integrable ha le_rfl).const_mul _

theorem W_cont (v a : ℝ) {q : V} (hq : (orderedPhotonChart q).2 ≠ 0) :
    ContinuousAt (W v a) q := by
  have ht : Continuous (fun p => (orderedPhotonChart p).1) := by
    simp only [ordered_photon_chart_time]
    exact (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous
  have hs := spatial_continuous.norm
  have hc := hs.continuousAt (x:=q) |>.inv₀ (norm_ne_zero_iff.mpr hq)
  have he : Continuous (fun p => exp (-(a*‖(orderedPhotonChart p).2‖))) :=
    Real.continuous_exp.comp (continuous_const.mul hs).neg
  have h : Continuous (fun p => (1+|(orderedPhotonChart p).1|)^2) :=
    (continuous_const.add ht.abs).pow 2
  exact continuousAt_const.mul ((he.continuousAt.div h.continuousAt
    (by positivity)).mul (continuousAt_const.add (hc.pow 2)))

include hv ha hδ

theorem budget_at (e : CTPhoton) (s d : Bool) (q : V) (i j : Bool)
    (hi : i = true → s = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖)
    (hj : j = true → d = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) :
    |e.value g a s d q|^2 ≤ (if i then K v a δ else W v a q)*
      (if j then K v a δ else W v a q) := by
  have hK := K_nn v a δ
  have hW := W_nn v a
  rcases (norm_nonneg (orderedPhotonChart q).2).eq_or_lt with hp|hp
  · simp only [value,if_pos hp.symm,abs_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    exact mul_nonneg (by split; exact hK; exact hW q) (by split; exact hK; exact hW q)
  have h := e.raw_bound g hv (by linarith : a < 2*a) s d q hp
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  have b₁ := side_bound v a ha hδ s q hp i hi
  have b₂ := side_bound v a ha hδ d q hp j hj
  dsimp only at b₁ b₂
  refine le_trans (le_of_eq ?_) (mul_le_mul b₁ b₂ ?_ ?_)
  · unfold K W;ring
  · unfold bulk; positivity
  · change 0 ≤ if i then K v a δ else W v a q
    split; exact hK; exact hW q

end UV.BoxLimit
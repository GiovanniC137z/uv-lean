import UV.ZeroRotationSign

/-! Sign of the two-mark response at every soft sequence no smaller than the mesh. The estimate is uniform in the charged translation, including a half-period translation. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.HeatMaxwell UV.ThermalTrace UV.ChargedGrid
variable {a m : ℝ}

theorem soft_sign (ha : 0<a) (hm : 0<m)
    {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (hd : ∀ i,0<d i) (hu : ∀ i,d i≤1) (mesh : Tendsto d l (𝓝 0))
    {p : ι → K} (hp : Tendsto p l (𝓝 0)) (hn : ∀ i,d i≤‖p i‖)
    (ht : ∀ i,⟪p i,(lockedUnit softTransverse).val⟫=0) :
    ∀ᶠ i in l,∀ y : K,
      (∑' k,thermalResponse m a softTransverse (p i) (boxMomentum (d i) k+y)) < 0 := by
  obtain ⟨A,hA,H⟩ := hot_error hm ha 3
  obtain ⟨c,hc,h⟩ := strict_deficit ha hm
  have hn' (i) : 0<‖p i‖ := (hd i).trans_le (hn i)
  have hq : Tendsto (fun i => ‖p i‖) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hp.norm,.of_forall fun i => (hn' i).ne'⟩
  have hsmall : Tendsto (fun i => A*d i) l (𝓝 0) := by simpa using mesh.const_mul A
  filter_upwards [hq.eventually h,hsmall.eventually_lt_const hc] with i hi hi'
  intro y
  have h0 := hd i
  have he := (abs_le.mp (H _ h0 (hu i) softTransverse (p i) y)).2
  rw [radial_response ha hm _ (norm_pos_iff.mp (hn' i)) (ht i)] at he
  have hs : A*d i^3 < c*‖p i‖^2 := by
    rw [show A*d i^3 = A*d i*d i^2 by ring]
    exact (mul_lt_mul_of_pos_right hi' (pow_pos h0 _)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (hn i) 2) hc.le)
  apply neg_of_mul_neg_right _ (pow_pos h0 4).le
  linarith

end UV.HeatRotation
import UV.ZeroThermalPacket

/-! Riemann limit about an arbitrary finite external momentum and the continuum sign on both sides of a spatial ray. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroThermalRiemannMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroThermalRiemannBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

theorem shift_bound {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (u : ConeUnitDirection) (z : V) :
    ∃ C : ℝ, 0≤C ∧ ∀ q k : V, ‖q‖ ≤ 1 →
      ‖thermalResponse m σ u (q+z) k‖ ≤ C*normalPacketWeight k := by
  obtain ⟨C,hC,H⟩ := response_pair_bound hm hs u (R:=1+‖z‖) (by positivity)
  refine ⟨C,hC,fun q k hq => ?_⟩
  rw [thermalResponse,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sub_le ..).trans
  exact H (q+z) k ((norm_add_le q z).trans (add_le_add hq le_rfl))

theorem shifted_grid {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {d : ι → ℝ} (mesh : Tendsto d l (𝓝 0)) (pos : ∀ᶠ i in l,0<d i)
    {p : ι → V} {z : V} (hp : Tendsto p l (𝓝 z))
    {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (u : ConeUnitDirection) :
    Tendsto (fun i => (d i)^4 * ∑' k,thermalResponse m σ u (p i) (boxMomentum (d i) k))
      l (𝓝 (∫ k,thermalResponse m σ u z k)) := by
  have hv : Tendsto (fun i => p i-z) l (𝓝 0) := by simpa using hp.sub_const z
  obtain ⟨C,hC,hb⟩ := shift_bound hm hs u z
  have hc : Continuous (Function.uncurry (fun q => thermalResponse m σ u (q+z))) := by
    have h := (response_continuous hm hs u).comp
      (show Continuous (fun x : V × V => (x.1+z,x.2)) by fun_prop)
    simp only [Function.comp_def,Function.uncurry] at h ⊢
    exact h
  have he := moving_riemann_packet mesh pos hv (fun q => thermalResponse m σ u (q+z)) hc hC hb
  simp only [sub_add_cancel,zero_add] at he
  exact he

local instance instZeroThermalRiemannMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroThermalRiemannBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

theorem positive_pair {m σ : ℝ} (hm : 0<m) (hs : 0<σ) :
    ∃ t : ℝ, 0<t ∧ (0 < ∫ k,heatWidthNativeResponse m σ k t) ∧
      (0 < ∫ k,heatWidthNativeResponse m σ k (-t)) := by
  obtain ⟨hl,hp⟩ := heat_width_divided_limit hm hs (readout:=fun _ => 1) tendsto_const_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < ∫ k,heatWidthNativeResponse m σ k t := by
    filter_upwards [hl.eventually_const_lt hp] with t ht
    by_contra! h
    exact ht.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
        zero_le_one) (sq_nonneg _))
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id (x:=𝓝 (0:ℝ))).neg.mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr (ne_of_gt ht)
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (ev.and
    ((hev.filter_mono (nhdsGT_le_nhdsNE 0)).and (hn.eventually hev))).exists
  exact ⟨t,ht,h₁,h₂⟩

end UV.ThermalTrace
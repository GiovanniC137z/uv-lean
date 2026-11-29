import UV.HeatLinkDeterminantCells

/-! The straight heat-link vacuum on a reciprocal four-lattice. The
spin multiplicity two, momentum-cell volume and physical mass remain
explicit in the leading asymptotic. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.HeatLinkDeterminant

def depthLog (m σ : ℝ) := log (1/(2*m^2*σ^2))
def mesh (m σ : ℝ) := sqrt (2*σ^2/depthLog m σ)
def modeLog (m σ : ℝ) (k : OSFourSpace) := log (1+‖k‖^2/m^2*exp (-2*σ^2*‖k‖^2))
def freeLog (b : NormalReciprocalBasis) (m σ : ℝ) := 2*∑' k : NormalReciprocalLattice b, modeLog m σ k
def cellVolume (b : NormalReciprocalBasis) := volume.real (ZSpan.fundamentalDomain b)

theorem cellVolume_pos (b : NormalReciprocalBasis) : 0 < cellVolume b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

theorem depthLog_tendsto {m : ℝ} (hm : 0<m) :
    Tendsto (depthLog m) (𝓝[>] 0) atTop := by
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun σ : ℝ => 2*m^2*σ^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x := 2*m^2)).mul (hid.pow 2),?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0<σ at hσ
    change 0<2*m^2*σ^2
    positivity
  change Tendsto (fun σ : ℝ => log (1/(2*m^2*σ^2))) _ _
  simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs)

theorem rescaled_mode {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (hL : 0<depthLog m σ) (k : OSFourSpace) :
    profile (depthLog m σ) (‖mesh m σ • k‖^2) = modeLog m σ k / depthLog m σ := by
  let L := depthLog m σ
  have hsq : mesh m σ^2 = 2*σ^2/L := sq_sqrt (by positivity)
  have hrate : exp L = 1/(2*m^2*σ^2) := exp_log (by positivity)
  have he : L*(1-(mesh m σ*‖k‖)^2) = L-(2*σ^2*‖k‖^2) := by
    rw [mul_pow,hsq]; field_simp [show L≠0 from hL.ne']
  rw [norm_smul,Real.norm_of_nonneg (show 0≤mesh m σ from sqrt_nonneg _)]
  unfold profile modeLog
  change log (1+L*(mesh m σ*‖k‖)^2*exp (L*(1-(mesh m σ*‖k‖)^2)))/L = _
  rw [he,exp_sub,hrate,mul_pow,hsq,show -2*σ^2*‖k‖^2 = -(2*σ^2*‖k‖^2) by ring,exp_neg]
  congr 3
  field_simp [show L≠0 from hL.ne',hm.ne',hσ.ne']

theorem free_log_asymptotic (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    Tendsto (fun σ => σ^4/(depthLog m σ)^3*freeLog b m σ) (𝓝[>] 0)
      (𝓝 (π^2/(12*cellVolume b))) := by
  have hL := depthLog_tendsto hm
  have hσlim : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (mesh m) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).mul (hσlim.pow 2)).div_atTop hL
    simpa only [mesh,Real.sqrt_zero] using h.sqrt
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0<mesh m σ := by
    filter_upwards [self_mem_nhdsWithin,hL.eventually_gt_atTop 0] with σ hσ hl
    change 0<σ at hσ
    exact sqrt_pos.mpr (div_pos (by positivity) hl)
  have H := (lattice_profile_limit b hL hz hp).div_const (2*cellVolume b)
  have he : (π^2/6)/(2*cellVolume b) = π^2/(12*cellVolume b) := by ring
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,hL.eventually_gt_atTop 0] with σ hσ hl
  change 0<σ at hσ
  simp only [rescaled_mode hm hσ hl,tsum_div_const,freeLog]
  have hsq : mesh m σ^2=2*σ^2/depthLog m σ := sq_sqrt (by positivity)
  rw [show mesh m σ^4 = (mesh m σ^2)^2 by ring,hsq]
  change _*cellVolume b*_ / _ = _
  field_simp [hl.ne',(cellVolume_pos b).ne']

theorem free_log_physical_volume (b : NormalReciprocalBasis) {m V : ℝ} (hm : 0<m)
    (hV : V*cellVolume b=(2*π)^4) :
    Tendsto (fun σ => σ^4/(depthLog m σ)^3*freeLog b m σ) (𝓝[>] 0) (𝓝 (V/(192*π^2))) := by
  convert free_log_asymptotic b hm using 2
  field_simp [(cellVolume_pos b).ne',Real.pi_ne_zero]
  nlinarith only [hV]

end UV.HeatLinkDeterminant

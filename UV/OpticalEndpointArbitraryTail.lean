import UV.OpticalEndpointArbitraryFibre
import UV.OpticalEndpointArbitraryAnalytic

/-! The principal-minor cutoff can be taken simultaneously with an operator-norm limit in the right vectors. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [DecidableEq I] (v u w:I→H)

theorem head_det (s:Finset I) :
    (nuclearSectionMatrix v u s).det=∑ t∈s.powerset,nuclearMinor v u t := by
  rw [nuclear_section_matrix_eq]
  simp only [one_smul]
  exact schur_cut_minor_sum s (fun i j=> -⟪v i,u j⟫)

theorem diagonal_limit (U:Finset I→I→H) (d:I→ℝ)
    (nn:∀ i,0≤d i) (summ:Summable d)
    (lim:∀ i,Tendsto (fun s=>U s i) atTop (𝓝 (u i)))
    (cap:∀ᶠ s in atTop,∀ i,‖v i‖*‖U s i‖≤d i) :
    Tendsto (fun s=>(nuclearSectionMatrix v (U s) s).det) atTop (𝓝 (schurNuclearDet v u)) := by
  classical
  let F:=fun s t:Finset I=>if t⊆s then nuclearMinor v (U s) t else 0
  have L (t:Finset I) : Tendsto (fun s=>F s t) atTop (𝓝 (nuclearMinor v u t)) := by
    have a:Tendsto (fun s:Finset I=>Matrix.of (fun i j:t=> -⟪v i,U s j⟫))
        atTop (𝓝 (Matrix.of (fun i j:t=> -⟪v i,u j⟫))) :=
      tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mpr fun j=>
        (tendsto_const_nhds.inner (𝕜:=ℂ) (lim j)).neg
    apply (continuous_id.matrix_det.continuousAt.tendsto.comp a).congr'
    filter_upwards [eventually_ge_atTop t] with s hs
    exact (if_pos (show t⊆s from hs)).symm
  have B:∀ᶠ s in atTop,∀ t:Finset I,‖F s t‖≤∏ i∈t,d i := by
    filter_upwards [cap] with s hs
    intro t
    unfold F
    split
    · exact (nuclear_minor_norm_le v (U s) t).trans
        (Finset.prod_le_prod (fun _ _=>by positivity) fun i _=>hs i)
    · rw [norm_zero]
      exact Finset.prod_nonneg fun i _=>nn i
  have h:=tendsto_tsum_of_dominated_convergence (schur_finset_product_summable d nn summ) L B
  apply h.congr
  intro s
  rw [head_det,tsum_eq_sum (s:=s.powerset) (fun t ht=>show F s t=0 from
    if_neg (fun h=>ht (Finset.mem_powerset.mpr h)))]
  exact Finset.sum_congr rfl fun t ht=>if_pos (Finset.mem_powerset.mp ht)


end AllStrength

end UV.OpticalMoment

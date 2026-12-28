import UV.PairDiracRepairTemporal
import UV.PairDiracRepairVacuum

/-! The bare transverse and instantaneous Coulomb covariances, with the harmonic mode prescribed. Two matter ends supply the exact integrable positive-width line, including both factors in the time frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Photon := OrderedTorusTransfer
abbrev photonLaw := orderedTorusTransferMeasure

variable (M : Model) (b : Kind)

def cov (q : Photon) : ℝ :=
  if q.1 = 0 then 0 else
    match b with
    | .coulomb => (‖orderedTorusMomentum M.δ q.1‖^2)⁻¹
    | .transverse => (q.2^2+‖orderedTorusMomentum M.δ q.1‖^2)⁻¹

def matter (a : ℝ) (q : Photon) :=
  endCost a b q.2 (orderedTorusMomentum M.δ q.1)

theorem cov_nonneg (q : Photon) : 0≤cov M b q := by
  cases b <;> simp only [cov] <;> split <;> positivity

theorem cov_meas : Measurable (cov M b) := by
  refine measurable_from_prod_countable_right ?_
  intro k
  cases b <;> simp only [cov] <;> split <;> fun_prop

theorem matter_meas (a : ℝ) : Measurable (matter M b a) := by
  refine measurable_from_prod_countable_right ?_
  intro k
  cases b <;> simp only [matter,endCost,timeCost,scalarWidth] <;> fun_prop

theorem gap_size : ∃ d : ℝ,0<d ∧ ∀ i,d≤M.δ i := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ M.δ Finset.univ_nonempty
  exact ⟨M.δ i,M.hd i,fun j => h j (Finset.mem_univ _)⟩

theorem cov_bounded :
    ∃ B : ℝ,0<B ∧ ∀ q : Photon, cov M b q ≤ B := by
  obtain ⟨d,hd,hδ⟩ := gap_size M
  refine ⟨(d^2)⁻¹,by positivity,fun q => ?_⟩
  unfold cov
  split_ifs with hk
  · positivity
  have hp := ordered_torus_gap hd hδ hk
  have hn := hd.trans_le hp
  cases b <;> apply (inv_le_inv₀ (by positivity) (by positivity)).mpr <;>
    nlinarith [sq_nonneg q.2]

theorem line_exact (a : ℝ) (q : Photon) :
    cov M b q * matter M b a q ^ 2 = b.torusLine M.δ (a/2) q := by
  have he (r : ℝ) : exp (-(a/2*r))^2 = exp (-(2*(a/2)*r)) := by
    rw [sq,←exp_add]; congr 1; ring
  cases b <;>
    simp only [matter,endCost,timeCost,cov,scalarWidth,OrderedPhotonKind.torusLine,
      orderedTorusTransverse,orderedTorusCoulomb,mul_pow,he] <;>
    split_ifs <;> simp only [zero_mul,one_pow,mul_one,div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring

theorem line_finite {a : ℝ} (ha : 0<a) :
    Integrable (fun q => cov M b q * matter M b a q ^ 2) photonLaw := by
  obtain ⟨d,hd,hδ⟩ := gap_size M
  simp only [line_exact]
  exact b.torusLine_integrable hd hδ (half_pos ha)

end UV.FixedShell

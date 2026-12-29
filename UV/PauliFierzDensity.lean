import UV.PauliFierzPolarization

/-! The exact radial mass of both physical polarizations. The three Cartesian components share this mass equally. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
variable (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s)

def gamma (r s:ℝ) := (6*π^2)⁻¹*(∫ t in Ioi (0:ℝ), t*filterF r s t^2)
def vacuumCost (r s:ℝ) := δ*(∫ k:Spatial,filterF r s ‖k‖^2/‖k‖^2)

theorem photon_mass (r s:ℝ) :
    (∫ k,filterF r s (freq k)^2 ∂photon)=3*gamma r s := by
  rw [photon_radial (fun t=>filterF r s t^2)]
  have hm:(volume : Measure Spatial).real (Metric.ball 0 1) = 4*π/3 := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
    ring
  have g:=integral_fun_norm_addHaar (volume:Measure Spatial) (fun t=>filterF r s t^2/t)
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,hm,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul] at g
  rw [g]
  have q:(∫ t in Ioi (0:ℝ),t^2*(filterF r s t^2/t))=(∫ t in Ioi (0:ℝ),t*filterF r s t^2):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have p:0<t:=ht
    field_simp
  rw [q,gamma,δ];field_simp;ring

include a h
theorem photon_mass_int :
    Integrable (fun k=>filterF r s (freq k)^2) photon := by
  have m:Measurable (filterF r s):=by unfold filterF;fun_prop
  refine (photon_decay_int (show 0<2*r from by linarith)).mono'
    ((m.comp freq_m).pow_const (2:ℕ)).aestronglyMeasurable (.of_forall fun k=>?_ )
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (filterF_pos ..).le (filterF_le r h _) 2).trans_eq ?_
  rw [sq,←exp_add];congr 1;ring

theorem gamma_pos : 0<gamma r s := by
  have eq:Function.support (fun k=>filterF r s (freq k)^2)=univ:=
    eq_univ_of_forall fun k=>pow_ne_zero 2 (filterF_pos ..).ne'
  have q:photon≠0:=by
    intro e
    have b:=photon_decay a
    rw [e,integral_zero_measure] at b
    have:=δ_pos
    exact (by positivity:0<2*δ*(π/(r/2)^2)).ne b
  have t:=integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) (photon_mass_int a h)
  rw [photon_mass,eq,Measure.measure_univ_pos] at t
  linarith [t.mpr q]

end UV.PauliFierz

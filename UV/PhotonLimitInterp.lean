import UV.PhotonLimitMeshWeight

/-! The bounded multiplier at each signed site is integrated against the actual piecewise constant Fourier weight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open UV.OpticalMoment.Model.Tower
namespace Mesh


def amplitude (x q:Spatial):=fuel q*cos ⟪q,x⟫
theorem amplitude_g (x q:Spatial):|amplitude x q|≤fuel q:=by
  rw [amplitude,abs_mul,abs_of_nonneg (fuel_nn _)]
  exact mul_le_of_le_one_right (fuel_nn _) (abs_cos_le_one _)
theorem amplitude_m (x:Spatial):Measurable (amplitude x):=
  fuel_m.mul (Real.continuous_cos.comp (continuous_id'.inner continuous_const)).measurable
theorem amplitude_ct {q:Spatial} (h:q≠0) (x:Spatial):ContinuousAt (amplitude x) q:=
  (fuel_ct h).mul (Real.continuous_cos.comp (continuous_id'.inner continuous_const)).continuousAt

def profile (R:ℝ) (x:Spatial) (f:Mode→ℝ) (q:Spatial):=amplitude x (snap R q)*lift R f q

variable {R M:ℝ} {f:Mode→ℝ} (r:1≤R) (a:0≤M) (b:∀ k,|f k|≤M)
include r a b
theorem profile_le (x:Spatial) {q:Spatial} (u:q≠0):
    ‖profile R x f q‖≤wall q*M:=by
  rw [profile,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((amplitude_g ..).trans (fuel_le r u)) (lift_abs a b R q)
    (abs_nonneg _) (wall_pos _).le
theorem profile_int (x:Spatial):Integrable (profile R x f):=
  (wall_int.mul_const M).mono' (((amplitude_m x).comp (snap_m _)).mul
    (lift_m ..)).aestronglyMeasurable (no_zero.mono fun _=>profile_le r a b x)

theorem density_sum (x:Spatial):HasSum (fun k=>(1/R)^3*(amplitude x (p R k)*f k))
    (∫ q,profile R x f q):=by
  have e:profile R x f=lift R (fun k=>amplitude x (p R k)*f k):=by
    ext q
    simp only [profile,lift,blank]
    split
    · rw [show snap R q=p R ⟨key R q,by assumption⟩ from mark_eq ..]
    rw [mul_zero]
  rw [e]
  exact accounted (zero_lt_one.trans_le r) _ (by rw [←e];exact profile_int r a b x)

end Mesh
end Cell
end UV.PhotonLimit

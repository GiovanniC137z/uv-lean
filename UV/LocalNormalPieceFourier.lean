import UV.LocalNormalPieceIntegrable

/-! The spatial transform recovers the exact exponential and reciprocal mass-shell factors times the two endpoint heat multipliers. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

theorem fourier_const (b:ℂ) (k:S) (f:S→ℂ):
    fourier k (fun z=>b*f z)=b*fourier k f:=by
  rw [fourier,fourier,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z;ring

theorem recover (j:Jet) {m t:ℝ} (p:0<m) (h:0<t) (d:ℝ) (k:S):
    fourier k (fun z=>c.piece j m d z t)=
    (j.symbol k*exp (-(t*‖k‖^2)))*
      ((exp (-√(m^2+‖k‖^2)*|d|)*c.coeff (√(m^2+‖k‖^2)):ℝ):ℂ):=by
  refine (mix (c.part_i j p h d) k).trans ?_
  rw [←c.multiplier p d k,←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  unfold part
  have u:=pos d r
  rw [fourier_const _ _ (fun z=>(j.K z (t+shift d r):ℂ)),
    j.transform (by positivity),show -((t+shift d r)*‖k‖^2)=
      -(t*‖k‖^2)+-(‖k‖^2)*shift d r by ring,exp_add]
  simp only [Complex.ofReal_mul];ring

end Clock
end UV.LocalNormal

import UV.LocalNormalScalarLine

/-! Averaging the measured scalar against its full free heat clock and the Gaussian displacement preserves the fourth-order spatial weight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.RigidFinish Clock
namespace Scalar
local notation "R" => (ℝ × ℝ)
local notation "Ω" => ((ℝ × ℝ) × S)

theorem unscale (m d:ℝ) (z:S) (a:ℝ):
    ((1+‖z‖)^4:ℝ)*line m d z a=
    ∫ p:Ω,tax m d z p*(Poisson.lifted (loc d z p) a:ℂ) ∂law:=by
  rw [line,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [tax,Poisson.lifted,←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1;field_simp

theorem line_tame {ι α:Type} [Fintype ι] {u:Sample ι→ℝ} (a:Window u)
    {m:ℝ} (p:0<m) (d:α→ℝ) (z:α→S):
    Tame (fun y x=>((1+‖z y‖)^4:ℝ)*line m (d y) (z y) (u x)):=by
  obtain ⟨W,w,l,e⟩:=tax_bound p
  simp_rw [unscale]
  refine tame_integral (w:=fun y r=>tax m (d y) (z y) r)
    (Poisson.tame a (fun y:α × Ω=>loc (d y.1) (z y.1) y.2))
    w l ?_ (fun _ _=>e ..) ?_
  · intro y;unfold tax loc rate Clock.shift mass twoBandDisplacementDensity;fun_prop
  intro y
  dsimp only [Poisson.lifted,poissonDensity,loc,Clock.shift]
  have g:=a.meas
  fun_prop

end Scalar
end UV.LocalNormal

import UV.LocalNormalSpectrumLaw

/-! Every marginal of the common normal process is a standard Gaussian. The nonlinear integral estimate is simultaneous in time and in the choice of region at the level of expectations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ Ambient}
namespace Process
variable (A : Process H m b)

variable (v : massive M h 0 0 = 1)

include v

theorem marginal (z : ℝ × S) :
    MeasurePreserving (fun u => A.X (z,u)) (white I) (gaussianReal 0 1) := by
  letI := countable_ambient b
  have g : Measurable (fun u => A.X (z,u)) := A.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨g,Measure.ext_of_charFun ?_⟩
  funext q
  rw [charFun_apply_real,integral_map g.aemeasurable (by fun_prop),charFun_gaussianReal]
  have e := field_character b (atPoint H m z) q
  have k : ‖atPoint H m z‖^2 = 1 := by
    rw [←real_inner_self_eq_norm_sq,atPoint,point_real,sub_self,sub_self,v]
  rw [k,mul_one] at e
  calc
    _ = ∫ u, character (q*fieldVar b (atPoint H m z) u) ∂white I := by
      apply integral_congr_ae
      filter_upwards [A.version z] with u hu
      rw [hu,character,Complex.ofReal_mul]
    _ = _ := by rw [e];simp [neg_div]

theorem uniform_cost (P : Depth) (d : P.δ < 3/5) {a : ℝ} (l : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (D : Region),
      Integrable (fun u => exp (a*(A.sectionAt t).Q D P u)) (white I) ∧
      1 ≤ (∫ u, exp (a*(A.sectionAt t).Q D P u) ∂white I) ∧
      log (∫ u, exp (a*(A.sectionAt t).Q D P u) ∂white I) ≤ K*D.V := by
  letI := countable_ambient b
  obtain ⟨K,k,r⟩ := Wave.uniform (H:=H) (m:=m) (b:=b) v P d l
  exact ⟨K,k,fun t => r (A.sectionAt t)⟩

end Process

end UV.LocalNormal.Spectrum

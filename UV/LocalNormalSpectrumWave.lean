import UV.LocalNormalSpectrumCylinder

/-! A single jointly measurable Gaussian field on all spatial centers. The same field and probability measure serve every region. -/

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
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable (H : Packet h) (m : 0 < M) (b : HilbertBasis I ℝ G)

structure Wave where
  lift : Space →ₗᵢ[ℝ] G
  X : S × (I → ℝ) → ℝ
  meas : Measurable X
  version : ∀ z, ⇑(fieldVar b (lift (state H m z))) =ᵐ[white I] fun u => X (z,u)

theorem has_wave [Countable I] (T : Space →ₗᵢ[ℝ] G) : Nonempty (Wave H m b) := by
  have r (i : I) : Continuous (fun z => coord b (T (state H m z)) i) :=
    continuous_const.inner (T.continuous.comp (state_cont H m))
  obtain ⟨X,g,d⟩ := measure_process b (fun z => T (state H m z)) (fun i => (r i).measurable)
  exact ⟨T,X,g,d⟩

namespace Wave
variable {H m b} (A : Wave H m b)

theorem variance (x : S) :
    (∫ u, A.X (x,u)^2 ∂white I) = massive M h 0 0 := by
  have a := real_time H m x x
  rw [sub_self,real_inner_self_eq_norm_sq,←A.lift.norm_map (state H m x),←white_sq b,←real_inner_self_eq_norm_sq,
    L2.inner_def] at a
  rw [←a]
  apply integral_congr_ae
  filter_upwards [A.version x] with u e
  rw [e,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem slice (x : S) : MemLp (fun u => A.X (x,u)) 2 (white I) :=
  (Lp.memLp _).ae_eq (A.version x)

theorem joint (D : Region) : MemLp A.X 2 (D.μ.prod (white I)) := by
  rw [memLp_two_iff_integrable_sq_norm A.meas.aestronglyMeasurable]
  refine (integrable_prod_iff ((A.meas.norm.pow_const 2).aestronglyMeasurable)).mpr
    ⟨.of_forall fun x => (A.slice x).integrable_norm_pow (p:=2) (by decide),?_⟩
  simp only [Real.norm_eq_abs,sq_abs,Real.norm_of_nonneg (sq_nonneg _),A.variance]
  exact integrable_const _

theorem spatial (D : Region) :
    ∀ᵐ u ∂white I, MemLp (fun x => A.X (x,u)) 2 D.μ := by
  filter_upwards [((A.joint D).integrable_norm_pow (p:=2) (by decide)).prod_left_ae]
    with u hu
  exact (memLp_two_iff_integrable_sq_norm
    (A.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hu

end Wave

end UV.LocalNormal.Spectrum

import UV.ThermalFinishLaw
import UV.ThermalFinishVacuum

/-! Integrate the ordinary real-field determinant once against the depth
law and the actual full Maxwell–Coulomb Gaussian law. The Fourier convention
is one inverse spatial volume and one inverse 2π on the carrier axis. -/
noncomputable section

open MeasureTheory Set
namespace UV.SectorPlane.Instantaneous

variable {δ : Fin 3 → ℝ} {d b : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i} {hb : 0 ≤ b}

namespace ElectricLaw

variable (W : ElectricLaw hd hδ hb)

/-- The scalar white noise enters only through the primitive. -/
def P (u : Depth × Sample) (x : TwoBandPoint) := W.Z none (u.1,x) u.2

/-- Transverse components on the three orthonormal spatial axes. -/
def A (u : Depth × Sample) (x : TwoBandPoint) : Spatial →L[ℝ] ℝ :=
  ∑ i : Fin 3, W.Z (some i) (u.1,x) u.2 • EuclideanSpace.proj (𝕜:=ℝ) i

theorem coordinate (u : Depth × Sample) (x : TwoBandPoint) (i : Fin 3) :
    W.A u x (spectralMarkSpatialUnit i).val = W.Z (some i) (u.1,x) u.2 := by
  simp [A,ContinuousLinearMap.sum_apply,spectralMarkSpatialUnit,EuclideanSpace.single_apply]

theorem readout_measurable (i : Port) :
    Measurable (fun z : (Depth × Sample) × TwoBandPoint => W.Z i (z.1.1,z.2) z.1.2) :=
  (W.measurable i).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem P_measurable : Measurable (Function.uncurry W.P) := W.readout_measurable none

theorem A_measurable : Measurable (Function.uncurry W.A) :=
  Finset.measurable_sum Finset.univ fun i _ => (W.readout_measurable (some i)).smul measurable_const

theorem A_at (u : Depth × Sample) : Measurable (W.A u) :=
  W.A_measurable.comp ((measurable_const (a:=u)).prodMk measurable_id)

theorem P_at (u : Depth × Sample) : Measurable (W.P u) :=
  W.P_measurable.comp ((measurable_const (a:=u)).prodMk measurable_id)

theorem A_periodic (u : Depth × Sample) (t : ℝ) (n : ℤ × ℤ × ℤ) (x : Spatial) :
    let L := periods δ
    W.A u (t,x + repairTorusMomentum (L 0) (L 1) (L 2) n) = W.A u (t,x) := by
  intro L
  simp only [A,L,W.periodic]

variable (T : ℝ) {κ m g : ℝ} (hκ : 0 < κ) (hg : |g| < m) (q : ℝ)
    (h : ℝ → ℝ) (hh : Measurable h) (hs : ∀ t, |h t| ≤ 1)

def det (u : Depth × Sample) : ℂ :=
  Complex.exp (switchedSlabLog T (W.A_at u) (W.P_at u) hg q
    (Real.sqrt_pos.mpr (mul_pos hκ u.1.2.1))
    (periods_pos hd hδ 0) (periods_pos hd hδ 1) (periods_pos hd hδ 2) h hh hs)

theorem det_positive (u : Depth × Sample) : 0 < (W.det T hκ hg q h hh hs u).re :=
  (switched_slab_positive T (W.A_at u) (W.P_at u) hg q
    (Real.sqrt_pos.mpr (mul_pos hκ u.1.2.1)) (periods_pos hd hδ 0) (periods_pos hd hδ 1)
    (periods_pos hd hδ 2) h hh hs (W.A_periodic u)).2

theorem depth_average (μ : Measure Depth) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ) (n : ℕ) :
    let D := W.det T hκ hg q h hh hs
    Integrable (fun u => (1+(u.1:ℝ)⁻¹)^n * (D u).re) (μ.prod W.ν) ∧
      Integrable D (μ.prod W.ν) ∧ 0 < ∫ u, (D u).re ∂μ.prod W.ν :=
  switched_slab_joint_vacuum (μ.prod W.ν) T (periods δ) (periods_pos hd hδ) hκ hg hc
    (fun u => u.1) (measurable_subtype_coe.comp measurable_fst) (fun u => u.1.2.1) (fun u => u.1.2.2)
    (hmom.comp_fst W.ν) W.A_measurable W.A_at W.P_measurable W.P_at W.A_periodic q h hh hs n

end ElectricLaw

/-- One depth and one common draw for all the loops. The measure of the
backgrounds is constructed independently of the charge. The constant term
is strictly positive and all polynomial inverse-depth costs are integrable. -/
theorem common_depth_vacuum (hd : 0 < d) (hδ : ∀ i, d ≤ δ i)
    (T : ℝ) {κ m g c : ℝ} (hκ : 0 < κ) (hg : 2*|g| < m) (hc : 0 < c)
    (μ : Measure Depth) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ)
    (h : ℝ → ℝ) (hh : Measurable h) (hs : ∀ t, |h t| ≤ 1) :
    ∃ W : ElectricLaw hd hδ (density_pos hd hδ).le, ∀ (q : ℝ) (n : ℕ),
      let D := W.det T hκ (show |g| < m by linarith [abs_nonneg g]) q h hh hs
      Integrable (fun u => (1+(u.1:ℝ)⁻¹)^n * (D u).re) (μ.prod W.ν) ∧
      Integrable D (μ.prod W.ν) ∧ 0 < ∫ u, (D u).re ∂μ.prod W.ν := by
  obtain ⟨W⟩ := electric_law hd hδ (density_pos hd hδ).le
  exact ⟨W,fun q n => W.depth_average T hκ (show |g| < m by linarith [abs_nonneg g]) q h hh hs μ hc hmom n⟩

end UV.SectorPlane.Instantaneous

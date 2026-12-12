import UV.WickBoundaryProbe
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution

/-! Concentrating smooth tests entirely inside the positive half-space
of the oriented Euclidean chart. The time coordinate uses the fixed
unit vector of that chart. The boundary itself meets no test support. -/

noncomputable section
namespace UV.CarrierTilt

open MeasureTheory Set Metric
open scoped ContDiff Topology

private theorem small_mass_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : OSPositiveTimeTest, (∫ z, u.value z) = 1 ∧
      Function.support u.value ⊆ ball 0 δ := by
  let c : OSFourSpace := (δ / 2) • (osAxis 0).val
  let φ : ContDiffBump c := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  have hc : ‖c‖ = δ / 2 := by
    unfold c
    rw [norm_smul, Real.norm_of_nonneg (by positivity), (osAxis 0).property, mul_one]
  have vs : tsupport (φ.normed volume) = closedBall c (δ / 4) := φ.tsupport_normed_eq
  have pc : 0 < φ.normed volume c := by
    rw [φ.normed_def, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]
    exact div_pos zero_lt_one φ.integral_pos
  have ht : tsupport (φ.normed volume) ⊆ {x | 0 < x 0} := by
    rw [vs]
    intro x hx
    have hdist : ‖x-c‖ ≤ δ / 4 := hx
    have hcoord := (PiLp.norm_apply_le (x-c) 0).trans hdist
    have h : |x 0 - δ/2| ≤ δ/4 := by
      simpa [c, osAxis, EuclideanSpace.single_apply, Real.norm_eq_abs] using hcoord
    change 0 < x 0
    linarith [(abs_le.mp h).1]
  refine ⟨⟨φ.normed volume, φ.contDiff_normed, φ.hasCompactSupport_normed, φ.nonneg_normed,
    ⟨c,pc⟩, ht⟩, φ.integral_normed, ?_⟩
  intro x hx
  have hm : x ∈ tsupport (φ.normed volume) := subset_tsupport _ hx
  rw [vs] at hm
  have hdist : ‖x-c‖ ≤ δ / 4 := hm
  rw [mem_ball_zero_iff]
  have h := norm_add_le (x-c) c
  rw [sub_add_cancel] at h
  linarith

private def scaled (a : ℝ) (ha : 0 < a) (u : OSPositiveTimeTest) : OSPositiveTimeTest where
  value z := a * u.value z
  smooth := contDiff_const.mul u.smooth
  compact := u.compact.mul_left (f := fun _ => a)
  nonneg z := mul_nonneg ha.le (u.nonneg z)
  nonzero := u.nonzero.imp fun _ h => mul_pos ha h
  positiveTime := (tsupport_mul_subset_right (f := fun _ => a) (g := u.value)).trans u.positiveTime

private theorem approximate (d : OSFourSpace → ℝ) (hd : Continuous d)
    (D : Set OSFourSpace) (hD : IsCompact D) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ v : OSPositiveTimeTest, ∀ x ∈ D, |(∫ z, v.value z * d (x-z)) - a*d x| ≤ ε := by
  obtain ⟨R,hR⟩ := hD.isBounded.subset_closedBall (0 : OSFourSpace)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : OSFourSpace) (1 + R)).uniformContinuousOn_of_continuous hd.continuousOn)
    (ε/a) (by positivity)
  obtain ⟨u,hu,hb⟩ := small_mass_one (δ := min δ 1) (by positivity)
  refine ⟨scaled a ha u, fun x hx => ?_⟩
  have osc (y : OSFourSpace) (hy : y ∈ ball x (min δ 1)) : dist (d y) (d x) ≤ ε/a := by
    have hy' := lt_min_iff.mp (mem_ball.mp hy)
    have hx' := mem_closedBall.mp (hR hx)
    apply (hmod _ _ _ _ hy'.1).le
    · exact mem_closedBall.mpr ((dist_triangle y x 0).trans (add_le_add hy'.2.le hx'))
    · exact mem_closedBall.mpr (hx'.trans (le_add_of_nonneg_left zero_le_one))
  have h := dist_convolution_le (div_nonneg hε.le ha.le) hb u.nonneg hu hd.aestronglyMeasurable osc
  change dist (∫ z, u.value z * d (x-z)) (d x) ≤ ε/a at h
  rw [Real.dist_eq] at h
  change |(∫ z, a * u.value z * d (x-z)) - a*d x| ≤ ε
  simp_rw [mul_assoc, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos ha]
  exact (mul_comm _ _).trans_le ((le_div_iff₀ ha).mp h)

/-- The same sequence approximates an even kernel at both reflected
points. Every test is nonzero, including the first (mass one) test. -/
theorem concentrating_bumps (d : OSFourSpace → ℝ) (hd : Continuous d)
    (hs : ∀ x, d (osTimeReflect x) = d x) (D : Set OSFourSpace) (hD : IsCompact D) :
    ∃ u : ℕ → OSPositiveTimeTest, ∀ n : ℕ, ∀ x ∈ D,
      |(∫ z, (u n).value z * d (x-z)) - ((n : ℝ)+1)*d x| ≤ 1/((n:ℝ)+1) ∧
      |(∫ z, (u n).value z * d (osTimeReflect x-z)) - ((n : ℝ)+1)*d x| ≤ 1/((n:ℝ)+1) := by
  have hK := hD.union (hD.image osTimeReflect_continuous)
  choose u hu using fun n : ℕ => approximate d hd _ hK (a := (n:ℝ)+1) (ε := 1/((n:ℝ)+1))
    (by positivity) (by positivity)
  refine ⟨u, fun n x hx => ⟨hu n x (Or.inl hx), ?_⟩⟩
  simpa only [hs x] using hu n (osTimeReflect x) (Or.inr ⟨x,hx,rfl⟩)

end UV.CarrierTilt

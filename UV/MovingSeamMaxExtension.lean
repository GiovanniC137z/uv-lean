import UV.MovingSeamMaxWindow

/-! Multiply the derivative by a smooth cutoff, then take a primitive. A constant shift allows the positive-test generator proof to handle signed observables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace Interior
variable (σ : ℝ → ℝ) (n : ℕ)

def slope (r : ℝ) := window n r * σ r

def value (r : ℝ) := ∫ x in middle..r, slope σ n x

variable {σ : ℝ → ℝ} (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))

include hc in
theorem regular : ContDiff ℝ 1 (slope σ n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r ∈ Ioo (0:ℝ) 1
  · exact (window n).contDiffAt.mul (hc.contDiffAt (isOpen_Ioo.mem_nhds hr))
  have he := (window_inner n).trans_le (le_of_not_gt (mt interior_dist.mp hr))
  have hh : Continuous (fun x => dist x middle) := continuous_id.dist continuous_const
  apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds he)] with x hx
  exact (congrArg (· * σ x) ((window n).zero_of_le_dist hx.le)).trans (zero_mul _)

include hc in
theorem derivative (r : ℝ) : HasDerivAt (value σ n) (slope σ n r) r := by
  have h := (regular n hc).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

include hc in
theorem value_c : Continuous (value σ n) :=
  continuous_iff_continuousAt.mpr (fun _ => (derivative n hc _).continuousAt)

def shift (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1)) :=
  (restrict_small (value_c n hc)).bound.choose

include hc in
theorem shifted (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ value σ n r + shift n hc := by
  have h := (restrict_small (value_c n hc)).bound.choose_spec.2 r
  rw [restrictRadial,retract_eq hr] at h
  exact neg_le_iff_add_nonneg'.mp (neg_le_abs _ |>.trans h)

def bounded (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1)) : Probe where
  H := positiveTest (fun x => value σ n x + shift n hc)
    ((value_c n hc).add continuous_const) (shifted n hc)
  p x := value σ n x + shift n hc
  q := slope σ n
  d := deriv (slope σ n)
  read x hx := by simp only [positiveTest,restrictRadial,retract_eq (Ioo_subset_Icc_self hx)]
  dp x := (derivative n hc x).add_const _
  dq x := ((contDiff_one_iff_deriv.mp (regular n hc)).1 x).hasDerivAt
  cd := (contDiff_one_iff_deriv.mp (regular n hc)).2

include hc in
theorem bounded_c : Continuous (bounded n hc).H.f :=
  restrict_c ((value_c n hc).add continuous_const)

end Interior

end UV.MovingChargedDepth.Maximal

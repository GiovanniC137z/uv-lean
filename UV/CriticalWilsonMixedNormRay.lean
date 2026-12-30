import UV.CriticalWilsonMixedNormVector

/-! Mean magnitude of the same measured field on a straight segment. It controls both the line integral and the first part of its endpoint derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)

open UV.RelativeSoft.Chord

def ray (D : ChordFrame) (s r : ℝ) (X : Sample) (x z : V) :=
  ∫⁻ t in Ioc (0:ℝ) 1, ‖field D s r X (x+t • z)‖ₑ

include hr in
theorem ray_meas {T : Type} [MeasurableSpace T] {f : T → Sample} {x z : T → V}
    (mf : Measurable f) (mx : Measurable x) (mz : Measurable z) :
    Measurable fun y => ray D s r (f y) (x y) (z y) := by
  apply Measurable.lintegral_prod_right' (f:=fun q : T × ℝ =>
    ‖field D s r (f q.1) (x q.1 + q.2 • z q.1)‖ₑ) (ν:=volume.restrict (Ioc (0:ℝ) 1))
  exact ((base_meas D hr s).comp ((mf.comp measurable_fst).prodMk
    ((mx.comp measurable_fst).add (measurable_snd.smul (mz.comp measurable_fst))))).enorm

include hr r1 hp in
theorem ray_cap (x z : V) :
    Cap μ₄ p (fun X => ray D s r X x z) (ENNReal.ofReal (fieldBound D s r p)) := by
  have m : Measurable (fun q : Sample × ℝ => ‖field D s r q.1 (x+q.2 • z)‖ₑ) :=
    ((base_meas D hr s).comp (measurable_fst.prodMk
      (measurable_const.add (measurable_snd.smul measurable_const)))).enorm
  have a := integrate (K:=fun X t => ‖field D s r X (x+t • z)‖ₑ)
    (ν:=volume.restrict (Ioc (0:ℝ) 1)) (B:=fun _ => ENNReal.ofReal (fieldBound D s r p))
    hp m (fun t => field_cap D hr r1 s hp _)
  simpa only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.ofReal_one,mul_one,ray] using a

theorem dot_bound (u w : V) :
    ‖inner ℝ u w‖ₑ ≤ ‖u‖ₑ*‖w‖ₑ := by
  simp only [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

theorem straight (X : Sample) (x z u : V) :
    ‖∫ t in (0:ℝ)..1, inner ℝ u (field D s r X (x+t • z))‖ₑ ≤
      ‖u‖ₑ * ray D s r X x z := by
  rw [intervalIntegral.integral_of_le zero_le_one,ray,
    ←lintegral_const_mul' ‖u‖ₑ _ enorm_ne_top]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun _ => dot_bound _ _)

theorem line_bound (X : Sample) (x z : V) :
    ‖line (field D s r X) x z‖ₑ ≤ ‖z‖ₑ * ray D s r X x z :=
  straight D s X x z z


end UV.CriticalWilson.MixedNorm

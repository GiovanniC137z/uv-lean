import UV.ZeroFlatScale

/-! The actual relative weight is measurable, positive and
uniformly bounded at each positive radius. No restrictions on
the real electric charge or on the period basis. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


open UV.RelativeSoft.Chord UV.RelativeSoft.ChordUnits UV.WilsonCharge

def gibbs (κ m s e : ℝ) (y : DepthPoint × Sample) :=
  (vacuum D κ m (sampled D s) e y).re

variable {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ)
include hm hκ

theorem gibbs_real (r : DepthPoint) (X : Sample) :
    0 < gibbs D κ m s e (r,X) ∧ (vacuum D κ m (sampled D s) e (r,X)).im = 0 := by
  unfold gibbs
  rw [scaled_equality D s r X hκ m e]
  exact positive _ (mul_pos (sqrt_pos.mpr hκ) hm) _
    (rescaled_periodic D _ s r X (sqrt_pos.mpr hκ)) e

theorem gibbs_meas : Measurable (gibbs D κ m s e) := by
  have hh : Measurable (vacuum D κ m (sampled D s) e) := by
    rw [show vacuum D κ m (sampled D s) e = fun y : DepthPoint × Sample =>
        chordDet (D.dilate (sqrt_pos.mpr hκ)) (rescaled D (sqrt κ) s y.1 y.2).hs e
          (sqrt κ*m) (rescaled D (sqrt κ) s y.1 y.2).ha.continuous from
      funext fun y => scaled_equality D s y.1 y.2 hκ m e]
    exact chordDet_measurable _ (mul_pos (sqrt_pos.mpr hκ) hm)
      (Real.continuous_sqrt.measurable.comp (measurable_subtype_coe.comp measurable_fst))
      (fun y => (rescaled D (sqrt κ) s y.1 y.2).hs) measurable_const
      (B:=fun y => (rescaled D (sqrt κ) s y.1 y.2).A)
      (rescaled_meas D _ s) (fun y => (rescaled D (sqrt κ) s y.1 y.2).ha)
      (fun y => rescaled_periodic D _ s y.1 y.2 (sqrt_pos.mpr hκ))
  exact Complex.continuous_re.measurable.comp hh

theorem gibbs_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : DepthPoint) (X : Sample),
      |gibbs D κ m s e (r,X)| ≤ exp (C/r.val^2) := by
  obtain ⟨C,hC,h⟩ := chordDet_bound (D.dilate (sqrt_pos.mpr hκ)) (mul_pos (sqrt_pos.mpr hκ) hm)
  refine ⟨C,hC,fun r X => ?_⟩
  let b := rescaled D (sqrt κ) s r X
  have he : b.σ^4 = r.val^2 := by
    change √r.val ^ 4 = _
    rw [show (4:ℕ)=2*2 by decide, pow_mul,sq_sqrt r.property.1.le]
  unfold gibbs
  rw [scaled_equality D s r X hκ m e]
  exact (Complex.abs_re_le_norm _).trans ((h b.σ b.hs e b.ha
    (rescaled_periodic D _ s r X (sqrt_pos.mpr hκ))).trans_eq (by rw [he]))

end UV.RelativeSoft.FlatPhoton
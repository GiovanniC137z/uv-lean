import UV.CriticalWilsonExponentialShifts

/-! A common event for all real charges in the window. The determinant deficit and the Maxwell probability use one exponent. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.Exponential

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.CellSpectrum UV.ChargeGrowth UV.HeatLinkDeterminant
open UV.CriticalWilson.Chords UV.CriticalWilson.MixedNorm
attribute [local instance] Measure.Subtype.measureSpace
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable {K ρ ε : ℝ}

def taper (r c γ : ℝ) := c*r^(-γ)

theorem room (k : 0 ≤ K) (g : 0 < rate B.α ρ) :
    ∃ c : ℝ, 0<c ∧ ∀ t : DepthPoint, ∃ T : Set Sample, MeasurableSet T ∧
      μ₄ T ≤ ENNReal.ofReal (exp (-(4*taper t.val c (rate B.α ρ)))) ∧
      ∀ {X : Sample} {u e : ℝ}, e ∈ window K ρ t → X ∉ T →
        ∀ a : B.Readout 1 t X u, a.p.Room B.m e (taper t.val c (rate B.α ρ)-1) := by
  obtain ⟨C,hC,v⟩ := exception B.D B.s (le_refl (0:ℝ))
  obtain ⟨b,hb,f⟩ := buy B.hm B.D (B.m⁻¹*C)
  let c := min 1 (b/(256*spendCost K))
  have h := spend_pos K
  refine ⟨c,by unfold c; positivity,fun t => ⟨event B K ρ C t,event_meas B t k ρ C,?_,?_⟩⟩
  · have p := t.property.1
    apply (v p t.property.2 (B.pos t) (B.small t) (show 0 ≤ K*t.val^ρ by positivity)
      (lift_two g t)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [lift_sq p]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_of_le_one_left (by positivity) (min_le_left ..)
  intro X u e he hX a
  have m := shifts B a k g hC hX he
  have d := f a.p e _ (above B t k g).1 m
  have p := t.property.1
  have j : taper t.val c (rate B.α ρ) ≤ b/spend a.p.σ (radius B K ρ t) := by
    rw [a.width]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
      (gain_radius B t K g hb)
  intro L hL
  exact le_trans (by linarith only [j] : 2*(taper t.val c (rate B.α ρ)-1) ≤
    2*(b/spend a.p.σ (radius B K ρ t)-1)) (d L hL)


end UV.CriticalWilson.Exponential

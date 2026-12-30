import UV.CriticalWilsonExponentialFinal

/-! The literal supremum in the weak-charge proof and the explicit quartic exponent at matching coefficients. -/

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

variable (G : Ground)

theorem supremum (a : B.Admitted G) (k : 0 ≤ K) (u : 0 ≤ ρ)
    (p : 0 < 7*B.α - 6 + 4*ρ) :
    0 < rate B.α ρ ∧ ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (M : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Sample → ℂ}, Insert J → amount J ≤ M → ∀ t : DepthPoint,
        sSup ((fun e => ‖iteratedDeriv n (B.radial v w G J t) e‖) '' window K ρ t) ≤
          C * exp (-(c*t.val^(-rate B.α ρ))) := by
  obtain ⟨g,c,b,h⟩ := window_bound B v w G a k u p
  refine ⟨g,c,b,fun n M => ?_⟩
  obtain ⟨C,d,f⟩ := h n M
  refine ⟨C,d,?_⟩
  intro J i j t
  have q := t.property.1
  have z : 0 ∈ window K ρ t := by
    change |(0:ℝ)| ≤ K*t.val^ρ
    rw [abs_zero]
    positivity
  apply csSup_le ((Set.nonempty_of_mem z).image _)
  rintro _ ⟨e,he,rfl⟩
  exact f i j t e he

theorem weak_charge (a : B.Matched G) (u : 0 < ρ)
    (p : 0 < 7*B.α - 6 + 4*ρ) :
    ∃ γ c : ℝ, 0<γ ∧ 0<c ∧ ∀ (n : ℕ) (J : Sample → ℂ), Insert J →
      ∃ C : ℝ, 0 < C ∧ ∀ t : DepthPoint,
        sSup ((fun e => ‖iteratedDeriv n (B.radial v w G J t) e‖) '' {e | |e| ≤ t.val^ρ}) ≤
          C * exp (-(c*t.val^(-γ))) := by
  obtain ⟨g,c,b,h⟩ := supremum B v w G (Or.inr ⟨a.1,a.2.le⟩) zero_le_one u.le p
  refine ⟨_,c,g,b,fun n J i => ?_⟩
  obtain ⟨C,d,f⟩ := h n (amount J)
  refine ⟨C,d,fun t => ?_⟩
  simpa only [Chords.window,one_mul] using f i le_rfl t

theorem quartic_chart (a : B.Matched G) (h : B.α = 1) (k : 0 ≤ K) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (M : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Sample → ℂ}, Insert J → amount J ≤ M → ∀ (t : DepthPoint) (e : ℝ), |e| ≤ K →
        B.magnitude v w G J n t e ≤ C * exp (-(c*t.val^(-(1/3:ℝ)))) := by
  have g : 0 < rate B.α 0 := by rw [h,quartic]; norm_num
  have b := integrated B v w G (Or.inr ⟨a.1,a.2.le⟩) k g
  simpa only [h,quartic,Real.rpow_zero,mul_one] using b


end UV.CriticalWilson.Exponential

import UV.CriticalWilsonExponentialMaxwell
import UV.CriticalWilsonExponentialAbsorb

/-! Exponential suppression of every radial charge derivative. Constants are uniform over the whole window and over L²-bounded insertions. -/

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

theorem integrated (G : Ground) (a : B.Admitted G) (k : 0 ≤ K) (g : 0 < rate B.α ρ) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (M : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Sample → ℂ}, Insert J → amount J ≤ M → ∀ (t : DepthPoint) (e : ℝ),
        |e| ≤ K*t.val^ρ →
        B.magnitude v w G J n t e ≤ C * exp (-(c*t.val^(-rate B.α ρ))) := by
  obtain ⟨c,hc,h⟩ := maxwell B v w k g
  obtain ⟨A,ha,b⟩ := B.at_threshold G a
  refine ⟨c/2,half_pos hc,fun n M => ?_⟩
  let z := costPower B.α 1 (Point.reach n)
  obtain ⟨C,d,f⟩ := h n M
  obtain ⟨L,p,r⟩ := absorb g hc (G.d+z)
  refine ⟨A*C*L+1,by positivity,?_⟩
  intro J hJ hj t e he
  have q := t.property.1
  rw [B.magnitude_eq]
  apply (mul_le_mul_of_nonneg_left (f hJ hj t e he) (rho_nn G t)).trans
  calc
    _ = (G.rho t*B.bill t)*(C*t.val^z * exp (-(taper t.val c (rate B.α ρ)))) := by
      unfold z; ring
    _ ≤ (A*t.val^G.d)*(C*t.val^z * exp (-(taper t.val c (rate B.α ρ)))) :=
      mul_le_mul_of_nonneg_right (b t) (by positivity)
    _ = A*C*(t.val^(G.d+z) * exp (-(taper t.val c (rate B.α ρ)))) := by
      rw [Real.rpow_add q]; ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (r t) (by positivity : 0 ≤ A*C)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

theorem window_bound (G : Ground) (a : B.Admitted G)
    (k : 0 ≤ K) (u : 0 ≤ ρ) (p : 0 < 7*B.α - 6 + 4*ρ) :
    0 < rate B.α ρ ∧ ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (M : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {J : Sample → ℂ}, Insert J → amount J ≤ M → ∀ (t : DepthPoint) (e : ℝ),
        |e| ≤ K*t.val^ρ →
        ‖iteratedDeriv n (B.radial v w G J t) e‖ ≤ C * exp (-(c*t.val^(-rate B.α ρ))) := by
  have g := rate_pos B u p
  obtain ⟨c,b,d⟩ := integrated B v w G a k g
  refine ⟨g,c,b,fun n M => ?_⟩
  obtain ⟨C,j,h⟩ := d n M
  exact ⟨C,j,fun {_} i m t e l => (B.radial_norm v w G i n t e).trans (h i m t e l)⟩


end UV.CriticalWilson.Exponential

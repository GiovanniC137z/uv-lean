import UV.CriticalWilsonExponentialMarked

/-! Averaged absolute bounds for all marked orders using the actual determinant and original probe. -/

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

theorem maxwell (k : 0 ≤ K) (g : 0 < rate B.α ρ) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (M : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J : Sample → ℂ}, Insert J → amount J ≤ M → ∀ (t : DepthPoint) (e : ℝ),
        e ∈ window K ρ t →
        (∫ X, ‖B.priced v w J n t e X‖ ∂μ₄) ≤
          C * B.bill t * t.val^costPower B.α 1 (Point.reach n) *
            exp (-(taper t.val c (rate B.α ρ))) := by
  obtain ⟨c,hc,h⟩ := room B k g
  obtain ⟨T,r⟩ := B.readouts zero_lt_one
  refine ⟨c,hc,fun n M => ?_⟩
  obtain ⟨A,ha,a⟩ := marked B v w n
  let j := Point.reach n
  have y := price_pos T M j
  refine ⟨A * price T M j,by positivity,?_⟩
  intro J b d t e he
  obtain ⟨E,m,p,z⟩ := h t
  obtain ⟨U,u,q⟩ := r t
  obtain ⟨i,l⟩ := expected u b d j m p
  let P := A * B.bill t * t.val^costPower B.α 1 j
  let x := taper t.val c (rate B.α ρ)
  have f (X : Sample) : ‖B.priced v w J n t e X‖ ≤ P * envelope U J j x E X :=
    a t X _ e x J E (q X).some (fun hX => z he hX _)
  have B₁ := t.property.1
  have B₂ := B.bill_pos t
  apply (integral_mono (B.priced_int v w b n t e).norm (i.const_mul _) f).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left l (by unfold P; positivity)).trans_eq
  unfold P j
  ring


end UV.CriticalWilson.Exponential

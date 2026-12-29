import UV.HeatLinkScoreMarginal

/-! Equalities for the normalized moments. The score is the ordinary derivative of the log determinant and the field reading has mean zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.PhotonLimit
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {L S H : Ω → ℝ} {q δ : ℝ} {W : Ω → ℝ → ℝ}
  (P : Weight μ)

structure Moments (P : Weight μ) (L S H : Ω → ℝ) (q δ : ℝ) : Prop where
  linear : (∫ x,L x ∂P.lawMeasure) = 0
  centered : (∫ x,S x ∂P.lawMeasure) = 0
  decomposition : (∫ x,L x^2 ∂P.lawMeasure) = q + (∫ x,H x ∂P.lawMeasure) +
    ∫ x,S x^2 ∂P.lawMeasure
  cross : (∫ x,L x * S x ∂P.lawMeasure) = (∫ x,L x^2 ∂P.lawMeasure) - q
  fluctuation : δ < 1 → (∫ x,S x^2 ∂P.lawMeasure) ≤ sharp δ * q

theorem moments (b : Balance μ W L q δ) (v : ∀ x,P.f x = W x 0)
    (p : testMoment μ P.f L 1 = 0)
    (d : ∀ x,S x * P.f x = iteratedDeriv 1 (W x) 0)
    (k : ∀ x,(H x + S x^2)*P.f x = iteratedDeriv 2 (W x) 0)
    (i : Integrable H P.lawMeasure) (j : Integrable (fun x => S x^2) P.lawMeasure)
    (a : Tendsto (fun t => (∫ x, changeLog W t x ∂P.lawMeasure)/t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x,H x ∂P.lawMeasure))) :
    Moments P L S H q δ := by
  have c := b.first
  have e := b.second
  simp only [←funext v] at c e
  have r : (∫ x,L x^2 ∂P.lawMeasure) = testMoment μ P.f L 2/P.mass := P.integral _
  have f : (∫ x,H x ∂P.lawMeasure) + (∫ x,S x^2 ∂P.lawMeasure) =
      (∫ x,L x^2 ∂P.lawMeasure) - q := by
    rw [←integral_add i j,P.integral]
    simp only [k]
    rw [e,r,sub_div]
    have z := P.large.ne'
    change _ - q*P.mass/P.mass = _
    rw [mul_div_cancel_right₀ _ z]
  refine ⟨?_,?_,by linarith only [f],?_,?_⟩
  · simp only [testMoment,pow_one] at p
    rw [P.integral,p,zero_div]
  · rw [P.integral]
    simp only [d,c,p,zero_div]
  · rw [P.integral,r]
    simp only [mul_assoc,d,b.mixed,e,sub_div]
    change _ - q*P.mass/P.mass = _
    rw [mul_div_cancel_right₀ _ P.large.ne']
  intro s
  have z := b.residual s P v _ a
  rw [variance,test_at_zero,p,zero_div,zero_pow (by decide : 2 ≠ 0),sub_zero] at z
  change testMoment μ P.f L 2/P.mass - q - _ ≤ _ at z
  rw [←r] at z
  linarith only [z,f]


end UV.HeatBulk.Score

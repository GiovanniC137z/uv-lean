import UV.HeatLinkScoreMoments

/-! For the negative log density the score is the free reading minus the log-determinant derivative. Centering and both score identities are explicit. -/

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

structure ByParts (P : Weight μ) (L S H : Ω → ℝ) (q δ : ℝ) : Prop where
  observable : MemLp L 2 P.lawMeasure
  gradient : MemLp (fun x => L x-S x) 2 P.lawMeasure
  integrable : Integrable H P.lawMeasure
  mean_zero : (∫ x,L x ∂P.lawMeasure) = 0
  centered : (∫ x,L x-S x ∂P.lawMeasure) = 0
  covariance : (∫ x,L x * (L x-S x) ∂P.lawMeasure) = q
  derivative : (∫ x,(L x-S x)^2 ∂P.lawMeasure) = ∫ x,q-H x ∂P.lawMeasure
  bound : (∫ x,q-H x ∂P.lawMeasure) ≤ (1+δ)*q

theorem integrate (r : Moments P L S H q δ)
    (l : MemLp L 2 P.lawMeasure) (s : MemLp S 2 P.lawMeasure)
    (i : Integrable H P.lawMeasure) (h : ∀ x, ‖H x‖ ≤ δ*q) :
    ByParts P L S H q δ := by
  haveI := P.probability
  have mass : P.lawMeasure.real univ = 1 := by simp
  have y := (memLp_two_iff_integrable_sq l.1).mp l
  have z := (memLp_two_iff_integrable_sq s.1).mp s
  have w : Integrable (fun x => L x * S x) P.lawMeasure := l.integrable_mul s
  refine ⟨l,l.sub s,i,r.linear,?_,?_,?_,?_⟩
  · rw [integral_sub (l.integrable (by norm_num)) (s.integrable (by norm_num)),
      r.linear,r.centered,sub_zero]
  · simp_rw [mul_sub,←pow_two]
    rw [integral_sub y w,r.cross]
    ring
  · simp_rw [show ∀ a b : ℝ,(a-b)^2=a^2-2*(a*b)+b^2 by intros;ring]
    rw [integral_add (y.sub' (w.const_mul 2)) z,integral_sub y (w.const_mul 2),
      integral_const_mul,integral_sub (integrable_const _) i,integral_const,
      mass,one_smul,r.cross,r.decomposition]
    ring
  have v := integral_mono ((integrable_const q).sub i) (integrable_const ((1+δ)*q))
    (show ∀ x,q-H x ≤ (1+δ)*q from fun x => by
      have t := (abs_le.mp (show |H x| ≤ δ*q from h x)).1
      linarith only [t])
  simpa only [Pi.sub_apply,integral_const,mass,one_smul] using v


end UV.HeatBulk.Score

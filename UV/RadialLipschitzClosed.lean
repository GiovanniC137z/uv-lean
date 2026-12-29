import UV.RadialLipschitzLimits
import UV.RadialLipschitzDifference

/-! The form distances of the localized eigenvectors are controlled by two L² distances. Their strong limit gives the identity on the completed domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (q:Fibre b)
  (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (Yform d π₀ n b s))

variable [CompleteSpace S] (tr:Trial (d.lift π₀) (Yform d π₀ n b s))
  {u:Chart.Space S} {E:ℝ} (eig:c.graph s u (E • u))
  {w:ℝ→ℝ} (t:Sequence w)

include p q h tr eig

theorem form_cauchy (x:ℕ→c.Y) (m:∀ k,c.j (x k)=(bounded (t.W k)).act u):CauchySeq x:=by
  have a:=(t.strong_value u).cauchySeq
  have b:=(t.strong_slope u).cauchySeq
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at a b ⊢
  have z:=(((a.pow 2).const_mul (E+s)).add (b.pow 2)).sqrt
  simp only [zero_pow (by decide:2≠0),mul_zero,zero_add,sqrt_zero] at z
  refine z.congr' (.of_forall fun k=>?_)
  rw [←distance p q h c (t.W k.1) (t.W k.2) tr eig (m k.1) (m k.2),sqrt_sq dist_nonneg]

theorem completed :
    ∃ z:c.Y,c.j z=t.limit.act u ∧ ‖z‖^2=(E+s)*‖c.j z‖^2+mass (deriv w) u:=by
  choose x a b using fun j=>smooth p q h c (t.W j) eig
  obtain ⟨z,y⟩:=cauchySeq_tendsto_of_complete (form_cauchy p q h c tr eig t x a)
  have jz:=(c.j.continuous.tendsto z).comp y
  refine ⟨z,tendsto_nhds_unique jz ((t.strong_value u).congr' (.of_forall fun i=>(a i).symm)),?_⟩
  rw [←t.gradient.size]
  exact tendsto_nhds_unique (y.norm.pow 2)
    ((((jz.norm.pow 2).const_mul (E+s)).add ((t.strong_slope u).norm.pow 2)).congr'
      (.of_forall fun i=>(b i).symm))


end UV.WilsonForm.Decay.Localization

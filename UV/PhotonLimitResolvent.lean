import UV.PhotonLimitMode

/-! The real-time quadratic inequalities survive the transform at every positive squared frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
namespace Mode
variable {F:ℝ→ℝ} {k δ:ℝ} (h:Mode F k δ) (μ:Measure ℝ) [IsFiniteMeasure μ]
  (s:∀ᵐ E ∂μ,0≤E) (e:∀ t,0≤t→lap μ t=F t)
include h s e

theorem filtered {a:ℝ} (p:0<a) (ω:ℝ):
    (1+δ)⁻¹*(value ω (k+a)/(2*k))≤(∫ E,value ω (E+a) ∂μ) ∧
    (∫ E,value ω (E+a) ∂μ)≤(1-δ)⁻¹*(value ω (k+a)/(2*k)):=by
  have b (c d:ℝ) (t:∀ {I:Type} [Fintype I] (x y:I→ℝ),
      d*toe (base k) x y≤c*toe F x y):
      d*(value ω (k+a)/(2*k))≤c*(∫ E,value ω (E+a) ∂μ):=by
    have v:=abel_cosine p (h.error c d t) ω
    rw [linear h.con (b_cont k) h.bound ⟨_,b_bound h.pos⟩ p,
        bare h.pos p,mixed p μ s e] at v
    exact sub_nonneg.mp v
  constructor
  · simpa using b 1 (1+δ)⁻¹ (fun x y=>by rw [one_mul];exact (h.both x y).1)
  simpa using b (-1) (-(1-δ)⁻¹) (fun x y=>by
    rw [neg_mul,neg_one_mul,neg_le_neg_iff];exact (h.both x y).2)

theorem stieltjes:UV.PhotonBand.Comparison (squared μ) k δ:=by
  intro x u
  let ω:=√x
  have w:0<ω:=Real.sqrt_pos.mpr u
  have q:ω^2=x:=Real.sq_sqrt u.le
  have v:=gaps.const_add k
  rw [add_zero] at v
  have b:Tendsto (fun n=>value ω (k+gap n)/(2*k)) atTop (𝓝 (value ω k/(2*k))):=
    (v.div (tendsto_const_nhds.add (v.pow 2)) (by positivity)).div_const _
  have z:=resolved μ s w
  have l:=le_of_tendsto_of_tendsto (b.const_mul (1+δ)⁻¹) z
    (Eventually.of_forall (fun n=>(filtered h μ s e (gap_pos n) ω).1))
  have r:=le_of_tendsto_of_tendsto z (b.const_mul (1-δ)⁻¹)
    (Eventually.of_forall (fun n=>(filtered h μ s e (gap_pos n) ω).2))
  rw [←q,resolution μ s]
  have c (d:ℝ):1/(d*(ω^2+k^2))=2*(d⁻¹*(value ω k/(2*k))):=by
    have :=h.pos
    rw [one_div,mul_inv]
    unfold value
    field_simp
  rw [c,c]
  exact ⟨mul_le_mul_of_nonneg_left l (by norm_num),mul_le_mul_of_nonneg_left r (by norm_num)⟩
end Mode

end Spectral
end UV.PhotonLimit

import UV.RadialLipschitzSequence

/-! Every real Lipschitz weight on the open interval admits the sequence. The extension and its derivatives agree locally with the supplied weight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

variable {w:ℝ→ℝ} {K:ℝ≥0}

theorem approximate (l:LipschitzOnWith K w interval):Nonempty (Sequence w):=by
  obtain ⟨f,a,g⟩:=l.extend_real
  choose v c b using fun n=>a.uniformContinuous.exists_contDiff_dist_le (sq_pos_of_pos (positive n))
  let W:ℕ→Weight:=fun n=>⟨average (v n) (step n),(average_smooth (c n) _).contDiffOn,
    |f 0|+2*K+2, by positivity,(estimate a c b n).1,(estimate a c b n).2⟩
  refine ⟨⟨W,|f 0|+2*K+2,fun _=>rfl,fun x hx=>?_,?_⟩⟩
  · rw [g hx]
    exact values a c b x
  filter_upwards [radial_ae,ae_restrict_of_ae a.ae_differentiableAt_real] with x hx d
  have e:w=ᶠ[𝓝 x] f:=Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ h=>g h
  rw [e.deriv_eq]
  exact derivatives c b d

theorem diff_ae (l:LipschitzOnWith K w interval):∀ᵐ r ∂dr,DifferentiableAt ℝ w r:=by
  obtain ⟨f,a,g⟩:=l.extend_real
  filter_upwards [radial_ae,ae_restrict_of_ae a.ae_differentiableAt_real] with x hx d
  exact d.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ h=>g h)


end UV.WilsonForm.Decay.Localization

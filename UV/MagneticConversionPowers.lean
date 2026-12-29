import UV.PauliFierzLimits

/-! Vectorwise spectral support from the boundedness of all rescaled inverse powers. No assumed joint diagonalization and no isolated-pole hypothesis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open PauliFierz.Spectral

theorem moment_cut {α:Type} [MeasurableSpace α] (ν:Measure α)
    {f:α→ℝ} (m:Measurable f) {C:ℝ}
    (g:∀ n:ℕ,Integrable (fun x=>(f x^n)^2) ν)
    (b:∀ n:ℕ,(∫ x,(f x^n)^2 ∂ν)≤C): ∀ᵐ x ∂ν,f x≤1:=by
  let a (n:ℕ) (x:α):=ENNReal.ofReal ((f x^n)^2)
  have d (n:ℕ):Measurable (a n):=by unfold a;fun_prop
  have k:(∫⁻ x,liminf (fun n=>a n x) atTop ∂ν)≤ENNReal.ofReal C:=by
    refine (lintegral_liminf_le d).trans ((liminf_le_limsup ..).trans ?_)
    refine limsup_le_of_le (h:=.of_forall fun n=>?_)
    unfold a
    rw [←ofReal_integral_eq_lintegral_ofReal (g n) (.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (b n)
  filter_upwards [ae_lt_top (Measurable.liminf d) (k.trans_lt ENNReal.ofReal_lt_top).ne] with x h
  by_contra! p
  have t:=ENNReal.tendsto_ofReal_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<f x^2 by nlinarith))
  exact h.ne (Tendsto.liminf_eq (show Tendsto (fun n=>a n x) atTop (𝓝 ⊤) from by
    simp only [a,Function.comp_def,←pow_mul,mul_comm _ 2] at t ⊢;exact t))

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {R:V→L[ℂ] V} (a:IsSelfAdjoint R) (v:V)

theorem scaled_support (b:ℝ) (h:∀ n:ℕ,‖((b • R)^n) v‖≤‖v‖):
    ∀ᵐ x ∂law a v,b*x.val≤1:=by
  refine moment_cut (law a v) (f:=fun x=>b*x.val) (C:=‖v‖^2) (by fun_prop) ?_ ?_
  · intro n
    exact (show Continuous (fun x:↥(spectrum ℝ R)=>( (b*x.val)^n )^2) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro n
  have p:=square_apply a v (f:=fun x:ℝ=>(b*x)^n) (by fun_prop)
  rw [cfc_pow (fun x:ℝ=>b*x) n R (by fun_prop) a,cfc_const_mul b (fun x=>x) R] at p
  have e:cfc (fun x:ℝ=>x) R=R:=cfc_id ℝ R a
  rw [e] at p
  refine p.symm.trans_le ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2


end UV.Conversion

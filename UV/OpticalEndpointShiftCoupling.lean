import UV.OpticalEndpointIncoming

/-! Joint continuity of both incoming components in a real coupling and in time. The estimates are local in both variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow
def vary (V:ℝ→ℂ) (r t:ℝ) := (r:ℂ)*V t

variable {V:ℝ→ℂ}

theorem vary_ct (v:Continuous V) (r:ℝ) : Continuous (vary V r) := continuous_const.mul v

theorem coupling_iter (m:ℝ) (v:Continuous V) (n:ℕ) :
    Continuous (fun z:ℝ × ℝ=>iter m (vary V z.1) n z.2) := by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>
    simp only [iter]
    refine intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun r t=>drive m (vary V r t) (iter m (vary V r) n t)) ?_
    change Continuous (fun x:ℝ × ℝ=>drive m (vary V x.1 x.2) (iter m (vary V x.1) n x.2))
    have a:Continuous (fun x:ℝ × ℝ=>vary V x.1 x.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (v.comp continuous_snd)
    exact ((continuous_const.mul ih.fst).add (a.mul ih.snd)).prodMk
      (((continuous_star.comp a).mul ih.fst).add (continuous_const.mul ih.snd))

theorem coupling_ct (m:ℝ) (v:Continuous V) :
    Continuous (fun z:ℝ × ℝ=>series m (vary V z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let a:=|q.1|+1
  let R:=|q.2|+1
  have h:a≥0:=by unfold a;positivity
  obtain ⟨C,hc,b⟩:=disk_bound m v R
  let K:=|m|+a*C
  have k:0≤K:=by unfold K;positivity
  have e:ContinuousOn (fun z:ℝ × ℝ=>series m (vary V z.1) z.2)
      (Icc (-a) a ×ˢ Icc (-R) R) := by
    refine continuousOn_tsum (fun n=>(coupling_iter m v n).continuousOn)
      (Real.summable_pow_div_factorial (K*R)) (fun n z hz=>?_)
    refine iter_disk k (fun t ht=>?_) n (abs_le.mpr hz.2)
    rw [vary,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul (abs_le.mpr hz.1)
      ((le_add_of_nonneg_left (abs_nonneg m)).trans (b t ht)) (norm_nonneg _) h)
  apply e.continuousAt
  have j (x:ℝ) : Icc (-(|x|+1)) (|x|+1)∈𝓝 x :=
    Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  exact prod_mem_nhds (j _) (j _)

end Flow

end UV.OpticalMoment

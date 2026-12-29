import UV.PauliFierzTruncate

/-! A diagonal multiplier on the particle core is closed under simultaneous L² limits. The common cutoffs approximate every vector of the maximal multiplication domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {T:Config→ℝ} (p:Symbol T)
theorem Symbol.mem_limit {z:Fock} {u:ℕ→D}
    (h:Tendsto (fun n=>embed (u n)) atTop (𝓝 z))
    (k:CauchySeq (fun n=>embed (p.action.op (u n)))):
    MemLp (diag T z.val) 2 fock:=by
  obtain ⟨w,l⟩:=cauchySeq_tendsto_of_complete k
  obtain ⟨s,b,r⟩:=(tendstoInMeasure_of_tendsto_Lp (tendsto_subtype_rng.mp h)).exists_seq_tendsto_ae
  obtain ⟨t,tmono,q⟩:=(tendstoInMeasure_of_tendsto_Lp
    ((tendsto_subtype_rng.mp l).comp b.tendsto_atTop)).exists_seq_tendsto_ae
  have a:∀ᵐ x ∂fock,∀ n,(p.action.op (u n)).val x=(T x:ℂ)*(u n).val x:=by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨f,m,eq⟩:=ket_surj (u n)
    rw [←eq,p.action.apply]
    filter_upwards [(m.diag p).rep,m.rep] with x hx hy
    change vec (diag T f) x=(T x:ℂ)*vec f x
    rw [hx,hy];rfl
  refine (Lp.memLp w.val).ae_eq ?_
  filter_upwards [a,q,r] with x ax qx rx
  change Tendsto (fun i=>(p.action.op (u (s (t i)))).val x) atTop (𝓝 (w.val x)) at qx
  simp_rw [ax] at qx
  exact tendsto_nhds_unique qx ((tendsto_const_nhds (x:=(T x:ℂ))).mul
    (rx.comp tmono.tendsto_atTop))

theorem Symbol.trial_cauchy {f:Wave} (h:State f) (k:MemLp (diag T f) 2 fock):
    CauchySeq (fun n=>embed (p.action.op (h.trial_test n).ket)):=by
  simp_rw [p.action.apply]
  have s:=Metric.cauchySeq_iff.mp (h.diag_limit p k).cauchySeq
  exact Metric.cauchySeq_iff.mpr s

end UV.PauliFierz

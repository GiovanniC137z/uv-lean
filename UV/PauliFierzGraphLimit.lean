import UV.PauliFierzCompare
import UV.PauliFierzClosure

/-! The closed form domain admits a sequence criterion and is independent of the real coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem domain_limit (z:Fock) :
    z∈Set.range (B.incl x e) ↔ ∃ u:ℕ→D,Tendsto (fun n=>embed (u n)) atTop (𝓝 z) ∧
      CauchySeq (fun n=>B.feature x e (u n)):=by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨g,h,l⟩:=mem_closure_iff_seq_limit.mp (B.init_dense x e y)
    choose u a using (show ∀ n,∃ v,B.init x e v=g n from h)
    rw [show g=(fun n=>B.init x e (u n)) from (funext a).symm] at l
    refine ⟨u,?_,(tendsto_subtype_rng.mp l).cauchySeq⟩
    simpa only [Function.comp_apply,Function.comp_def,incl_init] using
      ((B.incl x e).continuous.tendsto y).comp l
  rintro ⟨u,h,l⟩
  have l':=Metric.cauchySeq_iff.mp l
  have s:CauchySeq (fun n=>B.init x e (u n)):=Metric.cauchySeq_iff.mpr l'
  obtain ⟨y,w⟩:=cauchySeq_tendsto_of_complete s
  refine ⟨y,tendsto_nhds_unique ?_ h⟩
  simpa only [Function.comp_apply,Function.comp_def,incl_init] using
    ((B.incl x e).continuous.tendsto y).comp w

theorem domain_change (b:ℝ) : Set.range (B.incl x e) ⊆ Set.range (B.incl x b):=by
  intro z h
  obtain ⟨u,s,c⟩:=(B.domain_limit x e z).mp h
  refine (B.domain_limit x b z).mpr ⟨u,s,Metric.cauchySeq_iff.mpr ?_⟩
  obtain ⟨C,p,w⟩:=B.compare_norm x e b
  intro ε a
  obtain ⟨N,d⟩:=Metric.cauchySeq_iff.mp c (ε/(C+1)) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have r:=d m hm n hn
  rw [dist_eq_norm,←map_sub,lt_div_iff₀ (by positivity : 0<C+1)] at r
  rw [dist_eq_norm,←map_sub]
  refine (w _).trans_lt ((le_trans ?_ (le_refl _)).trans_lt r)
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem domain_range (b:ℝ):Set.range (B.incl x e)=Set.range (B.incl x b):=
  Set.Subset.antisymm (B.domain_change x e b) (B.domain_change x b e)

end Charge

end UV.PauliFierz

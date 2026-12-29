import UV.PauliFierzColumn

/-! Heat columns are continuous through time zero in the strong topology even when the generator is unbounded. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open UV.SeamResummed
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)
variable (p:A.IsPositive)

include a p

theorem heat_continuous (hd:DenseRange A): ContinuousOn (fun s=>heat A s u) (Ici 0):=by
  intro t ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let F:=fun s q=>ht s q-ht t q
  have c (s):Continuous (F s):=(ht_cont s).sub (ht_cont t)
  have q (s):cfc (F s) A u=heat A s u-heat A t u:=by
    unfold F heat;rw [cfc_sub _ _ _ (ht_cont s).continuousOn (ht_cont t).continuousOn,sub_apply]
  simp_rw [←q]
  apply multiplier_lim a u c hd (C:=2)
  · refine .of_forall fun s y hy _=>?_ 
    exact (norm_sub_le ..).trans (by linarith [ht_one s (sp_nn p hy),ht_one t (sp_nn p hy)])
  intro y hy hn
  have k:0<y:=(sp_nn p hy).lt_of_ne hn.symm
  have ht0:0≤t:=ht'
  have l:Continuous (fun s=>exp (-s*y⁻¹)-exp (-t*y⁻¹)):=by fun_prop
  have m:=l.continuousWithinAt (x:=t) (s:=Ici 0)
  unfold ContinuousWithinAt at m
  simp only [sub_self] at m
  refine m.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  unfold F;rw [ht_pos (show 0≤s from hs) k,ht_pos ht0 k]

end UV.PauliFierz.Spectral

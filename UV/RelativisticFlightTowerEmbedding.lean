import UV.RelativisticFlightTowerField

/-! Isometric block embedding and the operator series restricted to the selected physical momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K:Type} [DecidableEq K] {A:K × J→H→L[ℂ]H}

omit [DecidableEq K] in
theorem ins (k:K):Function.Injective (fun j:J=>(k,j)):=fun _ _ h=>congrArg Prod.snd h
omit [DecidableEq K] in
theorem miss (k:K) (i:K × J) (h:i∉range (fun j=>(k,j))):i.1≠k:=by
  rintro rfl
  exact h (mem_range_self i.2)

def block (k:K) (f:ℓ²(J,ℂ)):ℓ²(K × J,ℂ):=by
  refine ⟨fun i=>if i.1=k then f i.2 else 0,?_⟩
  apply (memℓp_gen_iff (p:=2) (by norm_num)).mpr
  apply ((ins k).summable_iff (fun i h=>by simp [miss _ i h])).mp
  simpa [Function.comp_def] using (square f).summable

theorem component (k:K) (f:ℓ²(J,ℂ)) (i:K × J):
    block k f i=if i.1=k then f i.2 else 0:=rfl

theorem common (k l:K) (f g:ℓ²(J,ℂ)):
    ⟪block k f,block l g⟫=if k=l then ⟪f,g⟫ else 0:=by
  refine (lp.hasSum_inner (block k f) (block l g)).unique ?_
  apply ((ins k).hasSum_iff (fun i h=>by simp [component,miss _ i h])).mp
  by_cases e:k=l
  · subst l
    simpa [Function.comp_def,component] using lp.hasSum_inner f g
  simp [Function.comp_def,component,e]
  exact hasSum_zero

def liftSite (k:K):ℓ²(J,ℂ)→L[ℂ]ℓ²(K × J,ℂ):=
  let F:ℓ²(J,ℂ)→ₗ[ℂ]ℓ²(K × J,ℂ):=
    { toFun:=block k
      map_add':=fun f g=>by ext i;by_cases h:i.1=k <;> simp [component,h]
      map_smul':=fun c f=>by ext i;by_cases h:i.1=k <;> simp [component,h] }
  F.mkContinuous 1 fun f=>by
    rw [one_mul]
    change ‖block k f‖≤_
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),common,if_pos rfl,←norm_sq_eq_re_inner]

theorem localized [DecidableEq J] (a:CAR A) (k:K) (f:ℓ²(J,ℂ)):
    HasSum (fun i=>f i • A (k,i)) (smeared a (block k f)):=by
  have t:=a.series (block k f)
  have h:=((ins k).hasSum_iff (f:=fun i=>block k f i • A i)
    (fun i h=>by simp [component,miss k i h])).mpr t
  simpa only [Function.comp_def,component,if_true] using h

end Model.Tower.Sea
end UV.OpticalMoment

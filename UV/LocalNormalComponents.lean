import UV.LocalNormalOffsets

/-! Take moments of whole matter components before extracting the connected coefficient. Deterministic spatial weights can be factored out exactly, including self-contractions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
variable {I:Type} {m:ℕ}
namespace Network
variable (G:Network n m I)
variable [LinearOrder I] [Fintype I]
variable {T J:Type} [Fintype J]
local notation "Z" => (T × (Fin n→S))
local notation "Samples" => (Sample (Fin (n+1)))

def acts (owner:J→I) (f:J→Z→Samples→ℂ) (i:I) (z:Z) (y:Samples):ℂ:=
  ∏ j∈Finset.univ.filter (fun j=>owner j=i),f j z y

def groups (owner:J→I) (f:J→Z→Samples→ℂ) (t:T→V→ℝ) (pos:Rel→V→S)
    (F:NormalField) (z:Z):ℂ:=
  fieldLinks F (t z.1) (pos z.2) (fun i=>acts owner f i z)

def LocalFactors (owner:J→I) (f:J→Z→Samples→ℂ):Prop:=
  ∀ j z x y,(∀ i,G.tag i=owner j→x i=y i)→f j z x=f j z y

omit [Fintype I] in
theorem acts_tame (owner:J→I) {f:J→Z→Samples→ℂ} (h:∀ j,Tame (f j)) (i:I):
    Tame (acts owner f i):=tame_prod _ f h

omit [Fintype I] in
theorem acts_respect {owner:J→I} {f:J→Z→Samples→ℂ} (l:G.LocalFactors owner f) (z:Z):
    respects G.tag (fun i=>acts owner f i z):=by
  intro i x y e
  apply Finset.prod_congr rfl
  intro j hj
  exact l j z _ _ fun v a=>e v (a.trans (Finset.mem_filter.mp hj).2)

theorem charge_of_component (owner:J→I) {f g:J→Z→Samples→ℂ} (w:J→Z→ℂ)
    (e:∀ j z y,f j z y=w j z*g j z y) (t:T→V→ℝ) (pos:Rel→V→S)
    (F:NormalField) (z:Z):
    groups owner f t pos F z=(∏ j,w j z)*groups owner g t pos F z:=by
  let c:=fun i=>∏ j∈Finset.univ.filter (fun j=>owner j=i),w j z
  have v:(fun i=>acts owner f i z)=(fun i y=>c i*acts owner g i z y):=by
    funext i y
    simp only [c,acts,e,Finset.prod_mul_distrib]
  unfold groups fieldLinks
  rw [v,linked_scale,show (∏ i,c i)=(∏ j,w j z) from Finset.prod_fiberwise _ _ _]

theorem groups_m [MeasurableSpace T] (owner:J→I) (F:NormalField)
    {f:J→Z→Samples→ℂ} (a:∀ j,Measurable (fun y:Z × Samples=>f j y.1 y.2))
    {t:T→V→ℝ} {pos:Rel→V→S} (b:Measurable t) (c:Measurable pos):
    Measurable (groups owner f t pos F):=by
  have v (i j:V):Measurable (fun y:Z=>F.cov (t y.1) (pos y.2) i j):=by
    have u:=(measurable_pi_iff.mp b)
    have e:=(measurable_pi_iff.mp c)
    exact massive_measurable F (((u i).sub (u j)).comp measurable_fst)
      (((e i).sub (e j)).comp measurable_snd)
  have h (i:I):Measurable (fun y:Z × Samples=>acts owner f i y.1 y.2):=
    Finset.measurable_fun_prod (f:=fun j (y:Z × Samples)=>f j y.1 y.2) _ (fun j _=>a j)
  exact measurable_linked (A:=fun y:Z=>F.cov (t y.1) (pos y.2))
    (f:=acts owner f) (fun _=>F.corr _ _) v h

end Network
end UV.LocalNormal

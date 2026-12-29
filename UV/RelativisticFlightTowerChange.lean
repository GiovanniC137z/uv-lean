import UV.RelativisticFlightTowerEmbedding

/-! Momentum-dependent changes of orthonormal basis, including the reverse norm-convergent series. The number of new labels can depend on the block. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K:Type} [DecidableEq K] [DecidableEq J] {A:K × J→H→L[ℂ]H}
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L:K→Type}
  (b:HilbertBasis J ℂ E) (c:∀ k,HilbertBasis (L k) ℂ E) (a:CAR A)

def wave (m:Σ k,L k):ℓ²(K × J,ℂ):=block m.1 (b.repr (c m.1 m.2))

omit [DecidableEq J] in
theorem orthogonal_waves [DecidableEq (Sigma L)] (m n:Σ k,L k):
    ⟪wave b c m,wave b c n⟫=if m=n then 1 else 0:=by
  obtain ⟨k,i⟩:=m
  obtain ⟨l,j⟩:=n
  change ⟪block k (b.repr (c k i)),block l (b.repr (c l j))⟫=_
  rw [common,LinearIsometryEquiv.inner_map_map]
  by_cases e:k=l
  · subst l
    classical
    rw [if_pos rfl,orthonormal_iff_ite.mp (c k).orthonormal]
    simp
  rw [if_neg e,if_neg (by rintro f;exact e (congrArg Sigma.fst f))]

def changed (a:CAR A) (m:Σ k,L k):H→L[ℂ]H:=smeared a (wave b c m)

theorem rotate [DecidableEq (Sigma L)]:CAR (changed b c a):=by
  constructor
  · intro m n
    have h:=field_inner a.mixed (wave b c m) (wave b c n)
    rw [orthogonal_waves] at h
    by_cases y:m=n
    · rw [if_pos y,one_smul] at h
      rw [if_pos y];exact h
    rw [if_neg y,zero_smul] at h
    rw [if_neg y];exact h
  exact fun i j=>field_anticommutes a.mixed a.skew _ _

theorem forward (k:K) (j:L k):
    HasSum (fun i=>⟪b i,c k j⟫ • A (k,i)) (changed b c a ⟨k,j⟩):=by
  simpa only [HilbertBasis.repr_apply_apply] using localized a k (b.repr (c k j))

theorem reverse (k:K) (i:J):
    HasSum (fun j=>⟪c k j,b i⟫ • changed b c a ⟨k,j⟩) (A (k,i)):=by
  let F: E→L[ℂ](H→L[ℂ]H):=(smeared a).comp ((liftSite k).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have y:F (b i)=A (k,i):=by
    change smeared a (block k (b.repr (b i)))=_
    rw [b.repr_self]
    have v:block k (lp.single 2 i 1:ℓ²(J,ℂ))=lp.single 2 (k,i) 1:=by
      ext ⟨l,j⟩
      by_cases r:l=k <;> by_cases t:j=i <;> simp [component,r,t]
    rw [v,at_basis]
  have g:=((c k).hasSum_repr (b i)).mapL F
  simp only [map_smul,HilbertBasis.repr_apply_apply,y] at g
  exact g

end Model.Tower.Sea
end UV.OpticalMoment

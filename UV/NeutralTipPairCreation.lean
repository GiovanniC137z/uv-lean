import UV.ThermalPairSmearedCAR

/-! Vacuum column of a particle–hole hopping form on fermion occupation
space. The two species use disjoint mode labels; their creation order fixes
the phase of the prepared pair. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.ThermalPair UV.ThermalPair.Occupation UV.ThermalPair.Smeared
open scoped ComplexInnerProductSpace ENNReal

variable {K I J : Type*} [LinearOrder K]
abbrev Matter (K : Type*) := Fock K Unit

def vacuum : Matter K := lp.single 2 (∅,()) 1

private theorem create_single (i : K) (S : Finset K) (fresh : i∉S) :
    creator i (lp.single 2 (S,()) (1:ℂ) : Matter K) =
      sign i S • lp.single 2 (insert i S,()) 1 := by
  apply lp.ext
  funext ⟨T,γ⟩
  cases γ
  rw [creator_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases eqn : T=insert i S
  · subst T
    simp [toggle,fresh,Finset.erase_insert fresh]
  · have ne : (T,())≠(insert i S,()) := by simpa using eqn
    have neq : (toggle i T,())≠(S,()) := by
      intro h
      have he := congrArg (toggle i) (congrArg Prod.fst h)
      change toggle i (toggle i T)=toggle i S at he
      rw [toggle_self,toggle,if_neg fresh] at he
      exact eqn he
    rw [lp.single_apply_ne _ _ _ neq,lp.single_apply_ne _ _ _ ne,mul_zero,mul_zero]

private theorem ann_vacuum (i : K) : annihilator i (vacuum : Matter K)=0 := by
  apply lp.ext
  funext ⟨T,γ⟩
  rw [annihilator_apply]
  by_cases hi : i∈T
  · simp [hi]
  · have ne : (toggle i T,γ)≠(∅,()) := by
      intro eqn
      have mem : i∈toggle i T := (mem_toggle_same i T).mpr hi
      have eqT : toggle i T=∅ := congrArg Prod.fst eqn
      rw [eqT] at mem
      exact (Finset.notMem_empty i) mem
    rw [vacuum,lp.single_apply_ne _ _ _ ne,mul_zero]; rfl

/-- One particle and one hole in the indicated order. -/
def pairState (p h : K) : Matter K := creator p (creator h vacuum)

private theorem pair_at {p h : K} (ne : p≠h) :
    pairState p h = sign p {h} • lp.single 2 ({p,h},()) 1 := by
  rw [pairState,vacuum,create_single h ∅ (Finset.notMem_empty _)]
  simp only [sign,parity,Finset.filter_empty,Finset.card_empty,pow_zero,Complex.ofReal_one,one_smul,Finset.insert_empty]
  exact create_single p {h} (by simpa using ne)

private theorem pair_labels (p : I→K) (h : J→K) (ip : Function.Injective p)
    (ih : Function.Injective h) (dis : ∀ i j,p i≠h j) :
    Function.Injective (fun a : I×J => ({p a.1,h a.2}:Finset K)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eqn
  change ({p i,h j}:Finset K)={p k,h l} at eqn
  have hp : p i ∈ ({p k,h l}:Finset K) := eqn ▸ Finset.mem_insert_self _ _
  have hh : h j ∈ ({p k,h l}:Finset K) := eqn ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Prod.ext (ip (by simpa [dis] using hp)) (ih (by simpa [(dis k j).symm] using hh))

theorem pair_orthonormal (p : I→K) (h : J→K) (ip : Function.Injective p)
    (ih : Function.Injective h) (dis : ∀ i j,p i≠h j) :
    Orthonormal ℂ (fun a : I×J => pairState (p a.1) (h a.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [pair_at (dis _ _),pair_at (dis _ _),inner_smul_left,inner_smul_right,lp.inner_single_left]
  by_cases eqn : a=b
  · subst b
    simp [RCLike.inner_apply]
  · have ne : (({p a.1,h a.2}:Finset K),())≠({p b.1,h b.2},()) :=
      fun e => eqn (pair_labels p h ip ih dis (congrArg Prod.fst e))
    rw [lp.single_apply_ne _ _ _ ne,inner_zero_right,mul_zero,mul_zero,if_neg eqn]

/-- Creation plus its adjoint, truncated only in the spatial mode sum. -/
def finiteHop (p : I→K) (h : J→K) (c : I×J→ℂ) (F : Finset (I×J)) :
    Matter K →L[ℂ] Matter K :=
  let P := ∑ a ∈ F, c a • (creator (p a.1)*creator (h a.2) : Matter K →L[ℂ] Matter K)
  P + star P

theorem finite_hop_vacuum (p : I→K) (h : J→K) (c : I×J→ℂ) (F : Finset (I×J)) :
    finiteHop p h c F vacuum = ∑ a ∈ F,c a • pairState (p a.1) (h a.2) := by
  classical
  have sc (i : K) : star (creator (Γ:=Unit) i)=annihilator i := by
    rw [ContinuousLinearMap.star_eq_adjoint,←occupation_adjoint,ContinuousLinearMap.adjoint_adjoint]
  simp only [finiteHop,star_sum,star_smul,star_mul,sc,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ann_vacuum,map_zero,smul_zero,Finset.sum_const_zero,add_zero,pairState]

/-- Any square-summable spatial kernel gives a norm limit of the vacuum
columns. Each prepared pair measures exactly its kernel coefficient. -/
theorem one_pair_vacuum_column (p : I→K) (h : J→K) (ip : Function.Injective p)
    (ih : Function.Injective h) (dis : ∀ i j,p i≠h j) (c : I×J→ℂ)
    (hc : Summable (fun a => ‖c a‖^2)) :
    ∃ w : Matter K,
      Filter.Tendsto (fun F => finiteHop p h c F vacuum) Filter.atTop (nhds w) ∧
      (∀ a : I×J, ⟪pairState (p a.1) (h a.2),w⟫=c a) ∧
      ‖w‖^2=∑' a,‖c a‖^2 := by
  classical
  let v := fun a : I×J => pairState (p a.1) (h a.2)
  have on : Orthonormal ℂ v := pair_orthonormal p h ip ih dis
  let a : ℓ²(I×J,ℂ) := ⟨c,memℓp_gen (by simpa using hc)⟩
  let L := on.orthogonalFamily.linearIsometry
  have col := on.orthogonalFamily.hasSum_linearIsometry a
  change HasSum (fun k => c k • v k) (L a) at col
  refine ⟨L a,?_,?_,?_⟩
  · simpa only [finite_hop_vacuum] using col
  · intro k
    have ev := (innerSL ℂ (v k)).hasSum col
    have point (j) : ⟪v k,c j • v j⟫ = if j=k then c k else 0 := by
      rw [inner_smul_right,orthonormal_iff_ite.mp on]
      by_cases e : j=k <;> simp [e,Ne.symm]
    exact ev.unique ((hasSum_ite_eq k (c k)).congr_fun point)
  · rw [L.norm_map]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) a

end UV.NeutralTipPair

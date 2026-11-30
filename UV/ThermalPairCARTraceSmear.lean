import UV.ThermalPairCARTraceOrdered
import UV.ContinueWilsonGraphHopSum

/-! Full-lattice smearing of the time-ordered thermal CAR contractions.
The operator smearing uses unconditional norm convergence. Each scalar
Wick pairing has an absolute sum over its independent source-slot labels. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real Filter Smeared
open scoped NNReal Topology

abbrev Profile := ℓ²(PairFermionMode,ℂ)

private local instance : LinearOrder PairFermionMode :=
  let e := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' e.choose e.choose_spec

private theorem mode_mixed (b : Bool) : MixedCAR (mode b) := by
  cases b
  · intro i j
    have h := occupation_mixed (K:=PairFermionMode) (Γ:=MaxwellMode→₀ ℕ) i j
    by_cases e : i=j <;> simpa [mode,e] using h
  · intro i j
    have h := occupation_mixed (K:=PairFermionMode) (Γ:=MaxwellMode→₀ ℕ) j i
    have adj (i : PairFermionMode) : star (creator (Γ:=MaxwellMode→₀ ℕ) i)=annihilator i := by
      rw [ContinuousLinearMap.star_eq_adjoint,←occupation_adjoint,ContinuousLinearMap.adjoint_adjoint]
    by_cases e : i=j
    · subst j
      simpa [mode,adj,ContinuousLinearMap.star_eq_adjoint,occupation_adjoint,add_comm] using h
    · simpa [mode,adj,ContinuousLinearMap.star_eq_adjoint,occupation_adjoint,e,Ne.symm e,add_comm] using h

structure Slot where
  create : Bool
  smear : Profile
  gap : ℝ≥0

def fieldAt (b : Bool) (f : Profile) := field (mode b) (fun i => f i)

private theorem field_converges (b : Bool) (f : Profile) :
    Tendsto (truncate (mode b) (fun i => f i)) atTop (𝓝 (fieldAt b f)) := by
  apply (smear_summable (mode_mixed b) _).hasSum
  simpa using (lp.memℓp f).summable (by norm_num)

private theorem diag_bound (A : Op) (z : JointOccupation) : ‖(A (ket z)) z‖≤‖A‖ := by
  have eq : ‖ket z‖=1 := by simp [ket,lp.norm_single]
  exact (lp.norm_apply_le_norm (by norm_num) (A (ket z)) z).trans ((A.le_opNorm _).trans_eq (by rw [eq,mul_one]))

private theorem gibbs_bound {s d m : ℝ} (hs : 0<s) (hd : 0<d) (hm : 0<m) (A : Op) :
    ‖gibbs s d m A‖≤‖A‖ := by
  let a := fun z : JointOccupation => (boltzmann s d m z:ℂ)*(A (ket z)) z
  have major := (boltzmann_summable hs hd hm).mul_right ‖A‖
  have le (z) : ‖a z‖≤boltzmann s d m z*‖A‖ := by
    rw [show ‖a z‖=‖(boltzmann s d m z:ℂ)‖*‖(A (ket z)) z‖ from norm_mul ..,
      Complex.norm_real,Real.norm_of_nonneg (show 0≤boltzmann s d m z from (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (diag_bound A z) (exp_pos _).le
  have sums := major.of_nonneg_of_le (fun z => norm_nonneg (a z)) le
  have Z := partition_pos hs hd hm
  rw [gibbs,norm_div,Complex.norm_real,Real.norm_of_nonneg Z.le,div_le_iff₀ Z,mul_comm]
  calc _ ≤ ∑' z, ‖a z‖ := norm_tsum_le_tsum_norm sums
       _ ≤ _ := (sums.tsum_le_tsum le major).trans_eq tsum_mul_right

/-- A bounded linear Gibbs state, with its actual physical partition. -/
def gibbsFunctional {s d m : ℝ} (hs : 0<s) (hd : 0<d) (hm : 0<m) : Op →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := gibbs s d m
      map_add' := gibbs_add hs hd hm
      map_smul' := fun c A => gibbs_smul _ _ _ c A } 1
    (fun A => (gibbs_bound hs hd hm A).trans_eq (one_mul _).symm)

def heatWord (d m : ℝ) (op : Slot→Op) (w : List Slot) : Op :=
  (w.map fun a => op a*freeHeat a.gap.property d m).prod

/-- The cutoff in every full-lattice profile can be removed in the
ordered product itself. The leading heat interval has length s>0 and
the actual normalization uses β=s+Σgaps. No damping is removed from
the intermediate factors. -/
theorem ordered_cutoff_limit {s d m : ℝ} (hs : 0<s) (hd : 0<d) (hm : 0<m) (w : List Slot) :
    let β := s+((w.map Slot.gap).sum:ℝ≥0)
    let normalized := fun A : Op => (partition s d m:ℂ)/(partition β d m:ℂ)*gibbs s d m A
    let F := fun S : Finset PairFermionMode => heatWord d m
      (fun a => truncate (mode a.create) (fun i => a.smear i) S) w
    let full := heatWord d m (fun a => fieldAt a.create a.smear) w
    Tendsto F atTop (𝓝 full) ∧ Tendsto (fun S => normalized (F S)) atTop (𝓝 (normalized full)) := by
  intro β normalized F full
  have H : Tendsto F atTop (𝓝 full) := tendsto_list_prod w (fun a _ =>
    (field_converges a.create a.smear).mul (tendsto_const_nhds (x := freeHeat a.gap.property d m)))
  exact ⟨H,tendsto_const_nhds.mul ((gibbsFunctional hs hd hm).continuous.continuousAt.tendsto.comp H)⟩

/-- Rewriting the normalized functional in the cutoff theorem recovers the
occupation-basis trace with a true leading heat operator and the full
circle partition function. -/
theorem normalized_heat_trace {s d m : ℝ} (hs : 0<s) (hd : 0<d) (hm : 0<m)
    (β : ℝ) (A : Op) :
    (partition s d m:ℂ)/(partition β d m:ℂ)*gibbs s d m A=
      (∑' z : JointOccupation, ((freeHeat hs.le d m*A) (ket z)) z)/(partition β d m:ℂ) := by
  have nz : (partition s d m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (partition_pos hs hd hm).ne'
  simp only [gibbs,ContinuousLinearMap.mul_apply,freeHeat_apply]
  field_simp

/-- The signed two-time CAR pairing, in the two cyclic orders; the
negative branch includes its fermionic exchange sign. -/
def orderedPair {β τ : ℝ} (hτ : 0≤τ) (ht : τ≤β) (d m : ℝ) (back : Bool)
    (i j : PairFermionMode) : ℂ :=
  if back then -splitTrace hτ ht d m (mode true i) (mode false j)
  else splitTrace hτ ht d m (mode false i) (mode true j)

private theorem pair_cap {β τ d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hs : 0≤τ) (ht : τ≤β) (back : Bool) (i j : PairFermionMode) :
    ‖orderedPair hs ht d m back i j‖ ≤ if i=j then (1:ℝ) else 0 := by
  have cap (s : ℝ) (pos : 0≤s) : exp (-s*energy d m i)/(1+exp (-β*energy d m i))≤1 := by
    apply (div_le_one (add_pos zero_lt_one (exp_pos _))).mpr
    exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos) (sqrt_nonneg _))).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  obtain ⟨f,g⟩ := ordered_rows hβ hd hm hs ht i j
  by_cases e : i=j
  · subst j
    cases back
    · rw [orderedPair,if_neg (by decide),f,if_pos rfl,if_pos rfl,one_mul,norm_div,
        ←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (add_pos zero_lt_one (exp_pos _)).le]
      exact cap τ hs
    · rw [orderedPair,if_pos rfl,g,if_pos rfl,if_pos rfl,one_mul,norm_neg,norm_div,
        ←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (add_pos zero_lt_one (exp_pos _)).le]
      exact cap (β-τ) (sub_nonneg.mpr ht)
  · cases back <;> simp [orderedPair,f,g,e]

/-- Absolute joint summability over all 2n source labels in an arbitrary
labelled Wick pairing, with an independent square-summable profile and
a physical time separation for each end. Distinct pairs may occupy the
same fermion mode. -/
theorem pairing_absolute {I : Type*} [Fintype I] {β d m : ℝ}
    (hβ : 0<β) (hd : 0<d) (hm : 0<m) (f g : I→Profile) (back : I→Bool)
    (τ : I→ℝ) (hs : ∀ a, 0≤τ a) (ht : ∀ a, τ a≤β) :
    Summable (fun z : I → PairFermionMode × PairFermionMode =>
      ‖∏ a, (f a (z a).1)*(g a (z a).2)*
        orderedPair (hs a) (ht a) d m (back a) (z a).1 (z a).2‖) := by
  classical
  let maj := fun (a : I) (p : PairFermionMode×PairFermionMode) =>
    if p.1=p.2 then ‖f a p.1‖*‖g a p.1‖ else 0
  have nz a p : 0 ≤ maj a p := by dsimp [maj]; split <;> positivity
  have sm (a) : Summable (maj a) := by
    apply (summable_prod_of_nonneg (nz a)).mpr
    have row (i : PairFermionMode) : HasSum (fun j => maj a (i,j)) (‖f a i‖*‖g a i‖) := by
      simpa only [maj,eq_comm] using (hasSum_ite_eq i (‖f a i‖*‖g a i‖))
    refine ⟨fun i => (row i).summable,?_⟩
    simp_rw [(row _).tsum_eq]
    exact lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) _ _
  apply (wilson_summable_product nz sm).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  rw [norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro a _
  obtain ⟨i,j⟩ := z a
  rw [norm_mul,norm_mul]
  have cap := pair_cap hβ hd hm (hs a) (ht a) (back a) i j
  by_cases e : i=j
  · subst j
    simpa only [maj,eq_self_iff_true,ite_true,mul_one] using mul_le_mul_of_nonneg_left cap (mul_nonneg (norm_nonneg (f a i)) (norm_nonneg (g a i)))
  · simpa only [maj,if_neg e,mul_zero] using mul_le_mul_of_nonneg_left cap (mul_nonneg (norm_nonneg (f a i)) (norm_nonneg (g a j)))

end UV.ThermalPair.CARTrace

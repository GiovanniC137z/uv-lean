import UV.ThermalFockTrace
import UV.ThermalResolventConstruction
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The inverse of the shifted free energy on the entire occupation
Hilbert space, including compactness from the free Gibbs sum. -/
noncomputable section
namespace UV.ThermalPair
open Real Set Filter
open scoped ComplexInnerProductSpace Topology

variable {ι : Type*}

abbrev OccupationHilbert (ι : Type*) := ℓ²(ι,ℂ)

private theorem squared_coordinates (x : OccupationHilbert ι) :
    HasSum (fun i => ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

private theorem coordinate_norm_bound (x y : OccupationHilbert ι) (f : ι → ℂ) {C : ℝ}
    (hC : 0≤C) (hf : ∀ i, ‖f i‖≤C) (hy : ∀ i, y i=f i*x i) : ‖y‖≤C*‖x‖ := by
  apply lp.norm_le_of_tsum_le (p := 2) (by norm_num) (mul_nonneg hC (norm_nonneg _))
  norm_num
  rw [mul_pow,←(squared_coordinates x).tsum_eq,←tsum_mul_left]
  exact (squared_coordinates y).summable.tsum_le_tsum (fun i => by
    rw [hy,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) _) (sq_nonneg _))
    ((squared_coordinates x).summable.mul_left _)

/-- Coordinate multiplication by a bounded scalar weight. -/
def occupationDiagonal (f : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    OccupationHilbert ι →L[ℂ] OccupationHilbert ι :=
  let L : OccupationHilbert ι →ₗ[ℂ] OccupationHilbert ι := {
    toFun := fun x => ⟨fun i => f i*x i, memℓp_gen (by
      suffices Summable (fun i => ‖f i*x i‖^2) by simpa using this
      exact ((squared_coordinates x).summable.mul_left (C^2)).of_nonneg_of_le
        (fun i => sq_nonneg _) (fun i => by
          rw [norm_mul,mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) _) (sq_nonneg _)))⟩
    map_add' := by intro x y; ext i; exact mul_add ..
    map_smul' := by intro a x; ext i; exact mul_left_comm .. }
  L.mkContinuous C fun x => coordinate_norm_bound x (L x) f hC hf (fun _ => rfl)

@[simp] theorem occupationDiagonal_apply (f : ι → ℂ) {C : ℝ} (hC : 0≤C) (hf : ∀ i, ‖f i‖≤C)
    (x : OccupationHilbert ι) (i : ι) : occupationDiagonal f hC hf x i = f i*x i := rfl

theorem occupationDiagonal_norm (f : ι → ℂ) {C : ℝ} (hC : 0≤C) (hf : ∀ i, ‖f i‖≤C) :
    ‖occupationDiagonal f hC hf‖ ≤ C :=
  (occupationDiagonal f hC hf).opNorm_le_bound hC fun x =>
    coordinate_norm_bound x _ f hC hf (fun _ => rfl)

private theorem compact_rank_one (l : OccupationHilbert ι →L[ℂ] ℂ) (v : OccupationHilbert ι) :
    IsCompactOperator (l.smulRight v) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact (l.smulRight v).toLinearMap zero_lt_one).mpr
  refine ⟨(fun a : ℂ => a • v) '' Metric.closedBall 0 ‖l‖,
    (isCompact_closedBall _ _).image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have cap := (l.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx))
  exact ⟨l x,by simpa using cap,rfl⟩

/-- Vanishing diagonal weights are compact, proved by finite-rank truncations
in the full operator norm. -/
theorem occupationDiagonal_compact (f : ι → ℂ) {C : ℝ} (hC : 0≤C) (hf : ∀ i, ‖f i‖≤C)
    (hfin : ∀ ε : ℝ, 0<ε → {i | ε ≤ ‖f i‖}.Finite) :
    IsCompactOperator (occupationDiagonal f hC hf) := by
  classical
  let D := occupationDiagonal f hC hf
  let b : HilbertBasis ι ℂ (OccupationHilbert ι) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hb (i : ι) : b i = lp.single 2 i 1 := rfl
  have hbi (i : ι) (x : OccupationHilbert ι) : ⟪b i,x⟫ = x i := by
    rw [←b.repr_apply_apply]; rfl
  have hs := isClosed_setOf_isCompactOperator (σ₁₂ := RingHom.id ℂ) (M₁ := OccupationHilbert ι) (M₂ := OccupationHilbert ι)
  change D ∈ {T : OccupationHilbert ι →L[ℂ] OccupationHilbert ι | IsCompactOperator T}
  rw [←hs.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let s := (hfin (ε/2) (half_pos he)).toFinset
  let P (i : ι) := (innerSL ℂ (b i)).smulRight (f i • b i)
  let T := ∑ i ∈ s, P i
  have hc (s : Finset ι) : IsCompactOperator (∑ i ∈ s, P i : OccupationHilbert ι →L[ℂ] OccupationHilbert ι) := by
    induction s using Finset.induction with
    | empty => simpa using (isCompactOperator_zero (M₁ := OccupationHilbert ι) (M₂ := OccupationHilbert ι))
    | insert i t hi ih => rw [Finset.sum_insert hi]; exact (compact_rank_one _ _).add ih
  refine ⟨T,hc s,?_⟩
  let g (i : ι) := if i∈s then 0 else f i
  have bound (i : ι) : ‖g i‖≤ε/2 := by
    by_cases hi : i∈s
    · simp [g,hi,(half_pos he).le]
    · have h := fun a : ε/2 ≤ ‖f i‖ => hi ((Set.Finite.mem_toFinset _).mpr a)
      simpa only [g,if_neg hi] using (not_le.mp h).le
  have hT (x : OccupationHilbert ι) (j : ι) : T x j = if j∈s then f j*x j else 0 := by
    have entry (i : ι) : P i x j = if j=i then f j*x j else 0 := by
      change (⟪b i,x⟫ • f i • b i : OccupationHilbert ι) j = _
      rw [hbi,hb]
      simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply]
      by_cases h : j=i
      · subst j; simp [mul_comm]
      · simp [h]
    rw [show T x = ∑ i ∈ s,P i x by simp [T,ContinuousLinearMap.sum_apply],lp.coeFn_sum,Finset.sum_apply]
    simp only [entry,Finset.sum_ite_eq]
  have eq : D-T=occupationDiagonal g (half_pos he).le bound := by
    ext x i
    change D x i - T x i = _
    rw [hT]
    simp only [D,occupationDiagonal_apply,g]
    by_cases hi : i ∈ s <;> simp [hi]
  have hh := occupationDiagonal_norm g (half_pos he).le bound
  rw [dist_eq_norm,eq]
  exact hh.trans_lt (half_lt_self he)

theorem free_energy_nonnegative (d m : ℝ) (x : FreeOccupation) : 0 ≤ freeEnergy d m x := by
  unfold freeEnergy Finsupp.sum
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  cases i <;> unfold referenceEnergy <;> positivity

/-- The complete free many-body Gibbs trace implies that each bounded
energy interval contains only finitely many occupations. -/
theorem free_energy_finite_sublevel {d m : ℝ} (hd : 0<d) (hm : 0<m) (E : ℝ) :
    {a : FreeOccupation | freeEnergy d m a ≤ E}.Finite := by
  have h := (free_reference_gibbs hd hm (by norm_num : (0:ℝ)<1)).tendsto_cofinite_zero
  have ev := h.eventually (gt_mem_nhds (exp_pos (-E)))
  have fin : {i : FreeOccupation | ¬ exp (-1*freeEnergy d m i)<exp (-E)}.Finite := ev
  exact fin.subset (fun a ha => by simp only [mem_setOf_eq,not_lt,exp_le_exp] at ha ⊢; linarith)

variable (E : ι → ℝ) (hE : ∀ i, 0≤E i)

include hE in
theorem reciprocal_bound {a : ℝ} (ha : 0<a) (i : ι) :
    ‖(((a+E i)⁻¹:ℝ):ℂ)‖ ≤ a⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg ha.le (hE i)))]
  exact inv_anti₀ ha (le_add_of_nonneg_right (hE i))

/-- The shifted diagonal free resolvent includes every allowed occupation. -/
def shiftedDiagonal {a : ℝ} (ha : 0<a) :=
  occupationDiagonal (fun i => (((a+E i)⁻¹:ℝ):ℂ))
    (inv_nonneg.mpr ha.le) (reciprocal_bound E hE ha)

@[simp] theorem shiftedDiagonal_apply {a : ℝ} (ha : 0<a) (x : OccupationHilbert ι) (i : ι) :
    shiftedDiagonal E hE ha x i = (((a+E i)⁻¹:ℝ):ℂ)*x i := rfl

theorem shiftedDiagonal_symmetric {a : ℝ} (ha : 0<a) :
    (shiftedDiagonal E hE ha).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪shiftedDiagonal E hE ha x,y⟫ = ⟪x,shiftedDiagonal E hE ha y⟫
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [shiftedDiagonal_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem shiftedDiagonal_injective {a : ℝ} (ha : 0<a) :
    Function.Injective (shiftedDiagonal E hE ha) := by
  intro x y h
  ext i
  have e := congrArg (fun v : OccupationHilbert ι => v i) h
  simp only [shiftedDiagonal_apply] at e
  have hn : a+E i ≠ 0 := (add_pos_of_pos_of_nonneg ha (hE i)).ne'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)) e

theorem shiftedDiagonal_compact {a : ℝ} (ha : 0<a)
    (finite : ∀ c : ℝ, {i | E i ≤ c}.Finite) :
    IsCompactOperator (shiftedDiagonal E hE ha) := by
  unfold shiftedDiagonal
  apply occupationDiagonal_compact
  intro ε he
  apply (finite (ε⁻¹-a)).subset
  intro i hi
  have hp : 0 < a+E i := add_pos_of_pos_of_nonneg ha (hE i)
  change ε ≤ ‖(((a+E i)⁻¹:ℝ):ℂ)‖ at hi
  rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hi
  have h := inv_anti₀ he hi
  rw [inv_inv] at h
  change E i ≤ ε⁻¹-a
  linarith only [h]

/-- The diagonal inverse solves the full free energy equation pointwise
and every square-summable free operator-domain vector is in its range. -/
theorem shiftedDiagonal_range {a : ℝ} (ha : 0<a) (x : OccupationHilbert ι) :
    x ∈ LinearMap.range (shiftedDiagonal E hE ha).toLinearMap ↔
      Memℓp (fun i => ((a+E i:ℝ):ℂ)*x i) 2 := by
  have nonzero (i : ι) : a+E i ≠ 0 := (add_pos_of_pos_of_nonneg ha (hE i)).ne'
  constructor
  · rintro ⟨y,e⟩
    change shiftedDiagonal E hE ha y=x at e
    rw [←e]
    convert lp.memℓp y using 1
    funext i
    rw [shiftedDiagonal_apply, ←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (nonzero i),Complex.ofReal_one,one_mul]
  · intro hx
    refine ⟨⟨_,hx⟩,?_⟩
    change shiftedDiagonal E hE ha ⟨_,hx⟩=x
    ext i
    rw [shiftedDiagonal_apply]
    change (((a+E i)⁻¹:ℝ):ℂ)*(((a+E i:ℝ):ℂ)*x i)=x i
    rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ (nonzero i),Complex.ofReal_one,one_mul]

end UV.ThermalPair

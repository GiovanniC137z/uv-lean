import UV.HeatLinkPairedSpectrum

/-! The nonzero levels of the mass-scaled skew block, with multiplicities.
The first projection is an inverse on the eigenspace, so no states are lost
by reducing to the positive Gram operator. -/
noncomputable section
open Filter Module
open scoped Topology ComplexInnerProductSpace
namespace UV.HeatLinkDeterminant
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def skew (U : H →L[ℂ] H) : Module.End ℂ (H × H) :=
  ((-U.adjoint.toLinearMap).comp (LinearMap.snd ℂ H H)).prod
    (U.toLinearMap.comp (LinearMap.fst ℂ H H))

def liftPair (U : H →L[ℂ] H) (z : ℂ) : H →ₗ[ℂ] (H × H) :=
  LinearMap.id.prod (z⁻¹ • U.toLinearMap)

theorem eigen_iff (U : H →L[ℂ] H) {z : ℂ} (hz : z ≠ 0) (w : H × H) :
    w ∈ Module.End.eigenspace (skew U) z ↔
    U.adjoint (U w.1) = (-z^2) • w.1 ∧ liftPair U z w.1 = w := by
  rw [Module.End.mem_eigenspace_iff]
  change (-U.adjoint w.2,U w.1) = (z • w.1,z • w.2) ↔
    _ ∧ (w.1,z⁻¹ • U w.1) = w
  constructor
  · intro h
    have ha : -U.adjoint w.2 = z • w.1 := congrArg Prod.fst h
    have hb : U w.1 = z • w.2 := congrArg Prod.snd h
    rw [hb,map_smul,show U.adjoint w.2 = -(z • w.1) from neg_eq_iff_eq_neg.mp ha,
      inv_smul_smul₀ hz,smul_neg,smul_smul,neg_smul,sq]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    have he : w.2 = z⁻¹ • U w.1 := congrArg Prod.snd hb.symm
    rw [he,map_smul,ha,neg_smul,smul_neg,neg_neg,smul_smul,sq,inv_mul_cancel_left₀ hz,smul_inv_smul₀ hz]

variable (b : HilbertBasis I ℂ H) (U : H →L[ℂ] H)

def level (z : ℂ) := {i : I | ((‖U (b i)‖^2 : ℝ):ℂ) = -z^2}

theorem level_finite (hs : Summable (fun i => ‖U (b i)‖^2))
    (he : ∀ i, U.adjoint (U (b i)) = ((‖U (b i)‖^2 : ℝ):ℂ) • b i)
    {z : ℂ} (hz : z ≠ 0) : (level b U z).Finite := by
  have hc := ThermalPair.compact_eigenvalue_cutoff_finite _ (gram_compact b U hs)
    b (fun i => ‖U (b i)‖^2) he (sq_pos_of_pos (norm_pos_iff.mpr hz))
  apply hc.subset
  intro i hi
  have h := congrArg norm (show ((‖U (b i)‖^2 : ℝ):ℂ) = -z^2 from hi)
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_neg,norm_pow] at h
  exact h.ge

omit [CompleteSpace H] in
private theorem constrained_coeff (i : I) (x : H) (c d : ℂ)
    (h : d * ⟪b i,x⟫ = c * ⟪b i,x⟫) (hne : c ≠ d) : b.repr x i = 0 := by
  rw [b.repr_apply_apply]
  exact by_contra fun hn => hne (mul_right_cancel₀ hn h.symm)

/-- A basis of each nonzero eigenspace. This covers coincident levels. -/
theorem pair_basis (hs : Summable (fun i => ‖U (b i)‖^2))
    (he : ∀ i, U.adjoint (U (b i)) = ((‖U (b i)‖^2 : ℝ):ℂ) • b i)
    {z : ℂ} (hz : z ≠ 0) :
    LinearIndependent ℂ (fun i : level b U z => liftPair U z (b i)) ∧
    Submodule.span ℂ (Set.range (fun i : level b U z => liftPair U z (b i))) =
      Module.End.eigenspace (skew U) z := by
  classical
  have hj : Function.Injective (liftPair U z) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨(b.orthonormal.linearIndependent.comp (fun i : level b U z => i.val)
    Subtype.val_injective).map' _ (LinearMap.ker_eq_bot.mpr hj),?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (eigen_iff U hz _).mpr
    change U.adjoint (U (b i)) = (-z^2) • b i ∧ _
    rw [he,i.property]
    exact ⟨rfl,rfl⟩
  intro w hw
  obtain ⟨hw',hl⟩ := (eigen_iff U hz _).mp hw
  let S := (level_finite b U hs he hz).toFinset
  have hm (i : I) : i ∈ S ↔ i ∈ level b U z := Set.Finite.mem_toFinset _
  have hout (i : I) (hi : i ∉ S) : b.repr w.1 i = 0 := by
    have hh : ⟪b i,U.adjoint (U w.1)⟫ = ⟪U.adjoint (U (b i)),w.1⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
    rw [hw',he,inner_smul_right,inner_smul_left,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal] at hh
    exact constrained_coeff b i w.1 _ _ hh (fun h => hi ((hm i).mpr h))
  have hsum : (∑ i ∈ S, b.repr w.1 i • b i) = w.1 :=
    (hasSum_sum_of_ne_finset_zero (s:=S) (f:=fun i => b.repr w.1 i • b i)
      (fun i hi => by simp only [hout i hi,zero_smul])).unique (b.hasSum_repr w.1)
  rw [←hl,←hsum,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,(hm i).mp hi⟩,rfl⟩)

omit [CompleteSpace H] in
/-- The two signs have the same index set, including multiplicity. -/
theorem signed_level (r : ℝ) (s : ℂ) (hs : s ^ 2 = -1) :
    level b U (s * r) = {i | ‖U (b i)‖^2 = r^2} := by
  ext i
  simp [level,mul_pow,hs,←Complex.ofReal_pow]

theorem positive_product [DecidableEq I] {m : ℝ} (hm : 0 < m)
    (hs : Summable (fun i => ‖U (b i)‖^2))
    (he : ∀ i, U.adjoint (U (b i)) = ((‖U (b i)‖^2 : ℝ):ℂ) • b i) :
    HasProd (fun i : {i // 0 < ‖U (b i)‖} => 1 + (m * ‖U (b i)‖)^2 / m^2)
      (chiralVacuum (fun i => U (b i))) := by
  let f (i : I) := 1 + ‖U (b i)‖^2
  have hsub : Function.mulSupport f ⊆ {i | 0 < ‖U (b i)‖} := by
    intro i hi
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => hi (by simp [f,←h]))
  have h := (hasProd_subtype_iff_of_mulSupport_subset hsub).mpr (singular_product b U hs he)
  convert h using 1
  funext i
  simp only [Function.comp_apply,f,mul_pow]
  field_simp
end UV.HeatLinkDeterminant

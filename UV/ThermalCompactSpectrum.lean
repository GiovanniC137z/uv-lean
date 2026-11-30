import UV.ContinueCollarCompactBasis
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Spectral basis and inverse energies of an injective compact positive
resolvent on a complex Hilbert space. -/
noncomputable section

open Set
open scoped ComplexInnerProductSpace Topology
namespace UV.ThermalPair

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem dense_complex_eigenspaces (T : H →L[ℂ] H) (compact : IsCompactOperator T)
    (sym : T.toLinearMap.IsSymmetric) :
    (⨆ e : ℂ, Module.End.eigenspace T.toLinearMap e).topologicalClosure = ⊤ := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  letI : IsScalarTower ℝ ℂ H := RestrictScalars.isScalarTower _ _ _
  obtain ⟨κ,b,e,hb⟩ := UV.CollarEigenmode.compact_symmetric_eigenbasis
    (T.restrictScalars ℝ) compact sym.restrictScalars
  let V := ⨆ z : ℂ, Module.End.eigenspace T.toLinearMap z
  have h (i : κ) : b i ∈ V := by
    apply (le_iSup (fun z : ℂ => Module.End.eigenspace T.toLinearMap z) (e i:ℂ))
    apply Module.End.mem_eigenspace_iff.mpr
    change T (b i)=(algebraMap ℝ ℂ (e i)) • b i
    rw [algebraMap_smul]
    exact hb i
  apply top_unique
  intro x _
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b.hasSum_repr x)
  exact Filter.Eventually.of_forall fun s => Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ => by
    change (b.repr x i) • b i ∈ V
    rw [←algebraMap_smul ℂ]
    exact V.smul_mem _ (h i))

/-- The eigenspaces are complex Hilbert spaces with their full
multiplicities, even when realification has doubled a multiplicity. -/
theorem compact_complex_eigenbasis (T : H →L[ℂ] H) (compact : IsCompactOperator T)
    (sym : T.toLinearMap.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (eigenvalue : ι → ℂ), ∀ i, T (b i)=eigenvalue i • b i := by
  let V := fun z : ℂ => Module.End.eigenspace T.toLinearMap z
  have closed (z : ℂ) : IsClosed (V z : Set H) := by
    have eq : (V z : Set H) = {x : H | T x=z • x} := by
      ext x; exact Module.End.mem_eigenspace_iff
    rw [eq]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
  letI (z : ℂ) : CompleteSpace (V z) := (closed z).completeSpace_coe
  choose J b _ using fun z : ℂ => exists_hilbertBasis ℂ (V z)
  let v := fun i : Σ z,J z => ((b i.1 i.2 : V i.1) : H)
  have ortho : Orthonormal ℂ v := sym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun z => (b z).orthonormal
  let M := (Submodule.span ℂ (range v)).topologicalClosure
  have hin (z : ℂ) : V z ≤ M := by
    let N := M.comap (V z).subtype
    have hN : IsClosed (N : Set (V z)) := (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
    have hspan : Submodule.span ℂ (range (b z)) ≤ N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨z,i⟩,rfl⟩)
    have h := (Submodule.span ℂ (range (b z))).topologicalClosure_minimal hspan hN
    rw [(b z).dense_span] at h
    exact fun x hx => h (Submodule.mem_top : (⟨x,hx⟩ : V z) ∈ (⊤ : Submodule ℂ (V z)))
  have all := (⨆ z,V z).topologicalClosure_minimal (iSup_le hin) (Submodule.isClosed_topologicalClosure _)
  rw [show (⨆ z,V z).topologicalClosure=⊤ from dense_complex_eigenspaces T compact sym] at all
  let B := HilbertBasis.mk ortho all
  refine ⟨_,B,fun i => i.1,fun i => ?_⟩
  rw [show B i=v i from congrFun (HilbertBasis.coe_mk ortho all) i]
  exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property

/-- Every resolvent eigenvalue is real and strictly positive. -/
theorem compact_positive_eigenbasis (T : H →L[ℂ] H) (compact : IsCompactOperator T)
    (positive : T.toLinearMap.IsPositive) (injective : Function.Injective T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (eigenvalue : ι → ℝ),
      ∀ i, 0<eigenvalue i ∧ T (b i)=(eigenvalue i:ℂ) • b i := by
  classical
  obtain ⟨ι,b,z,eig⟩ := compact_complex_eigenbasis T compact positive.isSymmetric
  refine ⟨ι,b,fun i => (z i).re,fun i => ?_⟩
  have unit : ⟪b i,b i⟫=(1:ℂ) := by simp [orthonormal_iff_ite.mp b.orthonormal]
  have val : ⟪b i,T (b i)⟫=z i := by rw [eig,inner_smul_right,unit,mul_one]
  have real : ((z i).re:ℂ) = z i := by
    simpa only [←val] using (positive.isSymmetric.coe_re_inner_self_apply (b i))
  have nn := positive.re_inner_nonneg_right (b i)
  change 0≤(⟪b i,T (b i)⟫).re at nn
  rw [val] at nn
  constructor
  · refine lt_of_le_of_ne nn ?_
    intro h
    change 0=(z i).re at h
    have tz : T (b i)=T 0 := by rw [eig,←real,←h]; simp
    exact (b.orthonormal.ne_zero i) (injective tz)
  · rw [real,eig]


omit [CompleteSpace H] in
/-- Each positive lower cutoff on the resolvent eigenvalues contains
finitely many basis states, counted with multiplicity. -/
theorem compact_eigenvalue_cutoff_finite {ι : Type*} (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (eigen : ∀ i, T (b i)=(e i:ℂ) • b i)
    {δ : ℝ} (hδ : 0<δ) : {i | δ≤e i}.Finite := by
  classical
  let U : Set ι := {i | δ≤e i}
  obtain ⟨t,ft,cover⟩ := Metric.totallyBounded_iff.mp
    (hc.isCompact_closure_image_closedBall 1).totallyBounded (δ/3) (by positivity)
  have points (i : U) : ∃ v : t, dist (T (b i.val)) (v:H)<δ/3 := by
    have hb : b i.val ∈ Metric.closedBall (0:H) 1 := by simp [b.orthonormal.norm_eq_one]
    have h := cover (subset_closure ⟨b i.val,hb,rfl⟩)
    simp only [Set.mem_iUnion,exists_prop] at h
    obtain ⟨z,hz,hy⟩ := h
    exact ⟨⟨z,hz⟩,hy⟩
  choose center close using points
  have inj : Function.Injective center := by
    intro i j eq
    by_contra h
    have neq : (i:ι)≠j.val := fun hh => h (Subtype.ext hh)
    have entry : ⟪b i.val,T (b i.val)-T (b j.val)⟫=(e i.val:ℂ) := by
      rw [inner_sub_right,eigen,eigen,inner_smul_right,inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal,orthonormal_iff_ite.mp b.orthonormal]
      simp [neq]
    have norm := norm_inner_le_norm (𝕜:=ℂ) (b i.val) (T (b i.val)-T (b j.val))
    rw [entry,Complex.norm_real,Real.norm_of_nonneg (hδ.le.trans i.property),
      b.orthonormal.norm_eq_one,one_mul,←dist_eq_norm] at norm
    have sep := dist_triangle (T (b i.val)) (center i:H) (T (b j.val))
    rw [eq,dist_comm (center j:H) (T (b j.val))] at sep
    have ci := close i
    rw [eq] at ci
    linarith only [close j, show δ ≤ e i.val from i.property, sep, ci, norm, hδ]
  letI := ft.fintype
  exact @Set.toFinite _ U (Finite.of_injective center inj)

omit [CompleteSpace H] in
/-- A compact strictly positive resolvent admits countably many eigenvectors
with multiplicity. No separability premise on the ambient space is required. -/
theorem compact_resolvent_countable {ι : Type*} (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (pos : ∀ i,0<e i)
    (eigen : ∀ i, T (b i)=(e i:ℂ) • b i) : Countable ι := by
  let U := fun n : ℕ => {i | 1/((n:ℝ)+1)≤e i}
  have h (n : ℕ) : (U n).Countable := (compact_eigenvalue_cutoff_finite T hc b e eigen (by positivity)).countable
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion h).mono
  intro i _
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (pos i)
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩


end UV.ThermalPair

import UV.ZeroSkewSections
import UV.WilsonChargeProbeCut

/-! A common finite cutoff for probes and the determinant, then a
strong Galerkin limit on every pair of probe vectors. The probes
occupy a finite border, independent of the charged momentum cutoff. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge Matrix Filter Finset
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology
namespace UV.CellSpectrum

open private det_reindex from UV.WilsonChargeProbeCut

variable {I H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype J] [DecidableEq J] [DecidableEq I] (b : HilbertBasis I ℂ H) (s : Finset I)

def borderSet (J : Type) [Fintype J] (s : Finset I) : Finset (I ⊕ J) :=
  s.disjSum Finset.univ

omit [DecidableEq I] in
theorem border_exhausts (J : Type) [Fintype J] : Tendsto (borderSet (I:=I) J) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro p
  filter_upwards [eventually_ge_atTop p.toLeft] with t ht
  exact subset_disjSum.mpr ⟨ht,subset_univ _⟩

def borderEquiv (J : Type) [Fintype J] (s : Finset I) : (s ⊕ J) ≃ borderSet J s where
  toFun
    | .inl a => ⟨.inl a.val,inl_mem_disjSum.mpr a.2⟩
    | .inr j => ⟨.inr j,inr_mem_disjSum.mpr (mem_univ _)⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ⟨a,inl_mem_disjSum.mp h⟩
    | ⟨.inr j,_⟩ => .inr j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a|j,h⟩ <;> rfl

def addProbes (u v : J → H) (a : TraceKernel I) : TraceKernel (I ⊕ J) :=
  (a.1-(Fintype.card J:ℂ), padKernel I J a.2 +
    probeBorder (fun i => b.repr (u i)) (fun i => b.repr (v i)))

def leftTest (u : J → H) : Matrix J s ℂ := fun i k => ⟪u i,b k⟫
def rightTest (v : J → H) : Matrix s J ℂ := fun k i => ⟪b k,v i⟫

omit [DecidableEq I] in
theorem probe_matrix (u v : J → H) (a : TraceKernel I) :
    (hsSection (borderSet J s) (addProbes b u v a).2).submatrix (borderEquiv J s) (borderEquiv J s) =
      fromBlocks (hsSection s a.2) (rightTest b s v) (-leftTest b s u) (-1) := by
  ext i j
  change matrixEntry (padKernel I J a.2 + probeBorder _ _)
    ((borderEquiv J s i).val) ((borderEquiv J s j).val) = _
  rw [bordered_entry]
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · exact b.repr_apply_apply (v j) i
  · change -conj (b.repr (u i) j) = -⟪u i,b j⟫
    rw [b.repr_apply_apply,inner_conj_symm]
  · rfl

omit [DecidableEq I] [DecidableEq J] in
theorem test_read (u v : J → H) (M : Matrix s s ℂ) (i j : J) :
    ((leftTest b s u * M) * rightTest b s v) i j =
      ⟪u i,schurWrite b s (toEuclideanCLM (n:=s) (𝕜:=ℂ) M (schurRead b s (v j)))⟫ := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [schurWrite,inner_sum,inner_smul_right]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]
  rfl

theorem probe_cut (u v : J → H) (a : TraceKernel I) (hu : IsUnit (1+hsSection s a.2)) :
    restoredCut (borderSet J s) (addProbes b u v a) =
      restoredCut s a * ((leftTest b s u * (1+hsSection s a.2)⁻¹) * rightTest b s v).det := by
  change Complex.exp (a.1-_) * regularizedDet (hsSection (borderSet J s) (addProbes b u v a).2) = _
  rw [det_reindex _ (borderEquiv J s),probe_matrix]
  exact bordered_det _ _ _ hu a.1

variable [CompleteSpace H]

theorem skew_probe (u v : J → H) (a : TraceKernel I) {T R : H →L[ℂ] H}
    (ht : T.adjoint = -T) (hr : (1+T)*R = 1)
    (h : ∀ i j, matrixEntry a.2 i j = ⟪b i,T (b j)⟫) :
    restoredHS (addProbes b u v a) = restoredHS a * Matrix.det (fun i j => ⟪u i,R (v j)⟫) := by
  have he (s : Finset I) : schurSection b s (1+T) = 1+hsSection s a.2 := by
    rw [section_shift]
    congr 1
    exact funext fun i => funext fun j => (h i j).symm
  have hd (s : Finset I) := skew_sections b s ht
  have hl (j : J) := inverse_sections_tendsto b (fun s => s) tendsto_id
    (1+T) R hr zero_le_one (fun s => (hd s).1) (fun s => (hd s).2) (v j)
  let M (s : Finset I) := (leftTest b s u * (1+hsSection s a.2)⁻¹) * rightTest b s v
  have hm : Tendsto M atTop (𝓝 (fun i j => ⟪u i,R (v j)⟫)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply ((tendsto_const_nhds (x:=u i)).inner (𝕜:=ℂ) (hl j)).congr
    intro s
    dsimp only [M]
    rw [he,test_read]
  have H₀ := restored_cut_joint (border_exhausts (I:=I) J)
    (tendsto_const_nhds (x:=addProbes b u v a))
  have H₁ := restored_cut_joint (show Tendsto (fun s : Finset I => s) atTop atTop from tendsto_id)
    (tendsto_const_nhds (x:=a))
  apply tendsto_nhds_unique H₀
  apply (H₁.mul (continuous_id.matrix_det.continuousAt.tendsto.comp hm)).congr
  intro s
  exact (probe_cut b s u v a (by rw [← he]; exact (hd s).1)).symm

end UV.CellSpectrum
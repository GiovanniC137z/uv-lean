import UV.VisitCycleIndependentSections
import Mathlib.Analysis.PSeries

/-! Finite-rank approximation in a moving family of Hilbert spaces' operators.
The two slots can have unrelated dimension. The point o records the uncompressed
operator. The filter need not contain o. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

/-- Strong-star convergence on converging vectors. -/
structure StrongPair (l : Filter X) (o : X) (A : X → H →L[ℂ] K) : Prop where
  left : ∀ u : X → H, Tendsto u l (𝓝 (u o)) → Tendsto (fun x => A x (u x)) l (𝓝 (A o (u o)))
  right : ∀ v : X → K, Tendsto v l (𝓝 (v o)) →
    Tendsto (fun x => (A x).adjoint (v x)) l (𝓝 ((A o).adjoint (v o)))

variable {A B : X → H →L[ℂ] K} {D : X → K →L[ℂ] G} {m n : ℕ}

theorem StrongPair.const (T : H →L[ℂ] K) : StrongPair l o (fun _ => T) :=
  ⟨fun _ h => T.continuous.continuousAt.tendsto.comp h,
   fun _ h => T.adjoint.continuous.continuousAt.tendsto.comp h⟩

theorem StrongPair.add (a : StrongPair l o A) (b : StrongPair l o B) :
    StrongPair l o (fun x => A x + B x) := by
  constructor
  · intro u h; exact (a.left u h).add (b.left u h)
  · intro v h
    simp only [map_add]
    exact (a.right v h).add (b.right v h)

theorem StrongPair.sub (a : StrongPair l o A) (b : StrongPair l o B) :
    StrongPair l o (fun x => A x - B x) := by
  constructor
  · intro u h; exact (a.left u h).sub (b.left u h)
  · intro v h
    simp only [map_sub]
    exact (a.right v h).sub (b.right v h)

theorem StrongPair.comp (d : StrongPair l o D) (a : StrongPair l o A) :
    StrongPair l o (fun x => (D x).comp (A x)) := by
  constructor
  · intro u h
    exact d.left (fun x => A x (u x)) (a.left u h)
  · intro v h
    simp only [ContinuousLinearMap.adjoint_comp]
    exact a.right (fun x => (D x).adjoint (v x)) (d.right v h)

/-- Actual finite rank at most n, with the dimension witness on the target. -/
def RankBound (n : ℕ) (T : H →L[ℂ] K) : Prop :=
  ∃ V : Submodule ℂ K, ∃ _ : FiniteDimensional ℂ V, Module.finrank ℂ V ≤ n ∧ ∀ h, T h ∈ V

omit [CompleteSpace H] [CompleteSpace K] in
theorem RankBound.zero : RankBound n (0 : H →L[ℂ] K) :=
  ⟨⊥, inferInstance, by simp, by simp⟩

/-- Expand a finite rank map in a basis of its output subspace, controlling
the input vectors by its operator norm, including the zero rank case. -/
theorem RankBound.expansion {T : H →L[ℂ] K} (h : RankBound n T) :
    ∃ (d : ℕ) (u : Fin d → H) (v : Fin d → K), d ≤ n ∧
    (∀ i, ‖u i‖ * ‖v i‖ ≤ ‖T‖) ∧ (∀ y, T y = ∑ i, ⟪u i,y⟫ • v i) := by
  obtain ⟨V,hV,hsize,mem⟩ := h
  let b := stdOrthonormalBasis ℂ V
  refine ⟨_,fun i => T.adjoint (b i : K),fun i => (b i : K),hsize,?_,?_⟩
  · intro i
    have hu : ‖(b i : K)‖ = 1 := b.orthonormal.norm_eq_one i
    have k := T.adjoint.le_opNorm (b i : K)
    rw [ContinuousLinearMap.adjoint.norm_map,hu,mul_one] at k
    simpa only [hu,mul_one] using k
  · intro y
    have eq := congrArg V.subtype (b.sum_repr (⟨T y,mem y⟩ : V))
    simp only [ContinuousLinearMap.adjoint_inner_left]
    simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,Submodule.subtype_apply] using eq.symm

/-- A continuous finite rank representation. No condition number bound
on the individual vectors is used in the trace estimate. -/
def Modes (l : Filter X) (o : X) (n : ℕ) (F : X → H →L[ℂ] K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → X → H) (v : I → X → K), Fintype.card I ≤ n ∧
    (∀ i, Tendsto (u i) l (𝓝 (u i o))) ∧ (∀ i, Tendsto (v i) l (𝓝 (v i o))) ∧
    ∀ x y, F x y = ∑ i, ⟪u i x,y⟫ • v i x

theorem RankBound.modes {T : H →L[ℂ] K} (h : RankBound n T) : Modes l o n (fun _ => T) := by
  obtain ⟨d,u,v,hd,_,eq⟩ := h.expansion
  exact ⟨Fin d,inferInstance,fun i _ => u i,fun i _ => v i,by simpa,
    fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds,fun _ => eq⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem Modes.rank (a : Modes l o n A) (x : X) : RankBound n (A x) := by
  classical
  obtain ⟨I,hI,u,v,card,_,_,eq⟩ := a
  let s := Set.range (fun i => v i x)
  refine ⟨Submodule.span ℂ s,Module.Finite.span_of_finite _ (Set.finite_range _),?_,?_⟩
  · refine (finrank_span_le_card s).trans (le_trans ?_ card)
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  · intro y
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

omit [CompleteSpace H] [CompleteSpace K] in
theorem Modes.add (a : Modes l o n A) (b : Modes l o m B) :
    Modes l o (n + m) (fun x => A x + B x) := by
  obtain ⟨I,_,u,v,h,hu,hv,f⟩ := a
  obtain ⟨J,_,p,q,k,hp,hq,g⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim u p,Sum.elim v q,by simpa using Nat.add_le_add h k,
    fun i => ?_,fun i => ?_,?_⟩
  · cases i with
    | inl i => exact hu i
    | inr i => exact hp i
  · cases i with
    | inl i => exact hv i
    | inr i => exact hq i
  · intro x y
    simp [Fintype.sum_sum_type,f,g]

omit [CompleteSpace H] [CompleteSpace K] in
theorem Modes.neg (a : Modes l o n A) : Modes l o n (fun x => -A x) := by
  obtain ⟨I,_,u,v,h,hu,hv,f⟩ := a
  exact ⟨I,inferInstance,u,fun i x => -v i x,h,hu,fun i => (hv i).neg,
    fun x y => by simp [f]⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem Modes.sub (a : Modes l o n A) (b : Modes l o m B) :
    Modes l o (n + m) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem Modes.strong (a : Modes l o n A) : StrongPair l o A := by
  obtain ⟨I,_,u,v,h,hu,hv,f⟩ := a
  have adj (x : X) (z : K) : (A x).adjoint z = ∑ i, ⟪v i x,z⟫ • u i x := by
    apply ext_inner_left ℂ
    intro y
    simp [ContinuousLinearMap.adjoint_inner_right,f,inner_sum,sum_inner,
      inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  constructor
  · intro w hw
    simp only [f]
    exact tendsto_finset_sum _ fun i _ => ((hu i).inner hw).smul (hv i)
  · intro z hz
    simp only [adj]
    exact tendsto_finset_sum _ fun i _ => ((hv i).inner hz).smul (hu i)

omit [CompleteSpace G] in
theorem Modes.pre (d : Modes l o n D) (a : StrongPair l o A) :
    Modes l o n (fun x => (D x).comp (A x)) := by
  obtain ⟨I,_,u,v,h,hu,hv,f⟩ := d
  exact ⟨I,inferInstance,fun i x => (A x).adjoint (u i x),v,h,fun i => a.right _ (hu i),hv,
    fun x y => by simp [f,ContinuousLinearMap.adjoint_inner_left]⟩

omit [CompleteSpace H] in
theorem Modes.post (a : Modes l o n A) (d : StrongPair l o D) :
    Modes l o n (fun x => (D x).comp (A x)) := by
  obtain ⟨I,_,u,v,h,hu,hv,f⟩ := a
  exact ⟨I,inferInstance,u,fun i x => D x (v i x),h,hu,fun i => d.left _ (hv i),
    fun x y => by simp [f,map_sum]⟩

end UV.VisitCycle

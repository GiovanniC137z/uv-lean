import UV.VisitSource

/-! Interpret the open inverse on the literal Hilbert direct sum. No
dimension factor enters the contraction bound on that norm either. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable [Fintype V] {A : Table H}

/-- The interaction U on the Hilbert direct sum of the charged slots. -/
def jointHilbert (A : Table H) : Op (PiLp 2 H) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ H
  e.symm.toContinuousLinearMap.comp ((joint A).comp e.toContinuousLinearMap)

omit [∀ i, CompleteSpace (H i)] in
theorem jointHilbert_apply (A : Table H) (x : PiLp 2 H) (i : V) :
    jointHilbert A x i = ∑ j, A i j (x j) := joint_apply _ _ _

/-- The two continuous linear realizations of the inverse agree on every input. -/
theorem green_hilbert (h : ‖joint A‖ < 1) (h₂ : ‖jointHilbert A‖ < 1) (u : ∀ i,H i) :
    solve (jointHilbert A) (WithLp.toLp 2 u) = WithLp.toLp 2 (green A u) := by
  let z := WithLp.toLp 2 (green A u)
  have t : z - jointHilbert A z = WithLp.toLp 2 u := by
    exact congrArg (WithLp.toLp 2) (green_right h u)
  rw [←t,solve_left h₂]

variable [DecidableEq V] {E : Type*} (src dst : E → V)
  (T : ∀ e, H (src e) →L[ℂ] H (dst e))

omit [∀ i, CompleteSpace (H i)] in
theorem placed_hilbert (e : E) (y : PiLp 2 H) :
    jointHilbert (place src dst T e) y = WithLp.toLp 2 (Pi.single (dst e) (T e (y (src e)))) := by
  ext i
  rw [jointHilbert_apply]
  by_cases he : i = dst e
  · subst i
    rw [Finset.sum_eq_single_of_mem (src e) (Finset.mem_univ _) (fun j _ hj => by
      rw [place_zero src dst T e (dst e) j (Or.inr (Ne.symm hj)),ContinuousLinearMap.zero_apply])]
    rw [place_self,PiLp.toLp_apply,Pi.single_eq_same]
  · simp only [place_zero src dst T e i _ (Or.inl (Ne.symm he)),ContinuousLinearMap.zero_apply,
      Finset.sum_const_zero,PiLp.toLp_apply,Pi.single_eq_of_ne he]

variable [Fintype E]

omit [∀ i, CompleteSpace (H i)] in
theorem assembled_hilbert_le :
    ‖jointHilbert (assemble src dst T)‖ ≤ ∑ e, ‖T e‖ := by
  have split : jointHilbert (assemble src dst T) = ∑ e, jointHilbert (place src dst T e) := by
    apply ContinuousLinearMap.ext
    intro y
    ext i
    have ev (z : E → PiLp 2 H) : (∑ e, z e) i = ∑ e, z e i :=
      map_sum (PiLp.proj 2 (𝕜:=ℂ) (β:=H) i) z Finset.univ
    rw [ContinuousLinearMap.sum_apply,ev]
    simp only [jointHilbert_apply,assemble,ContinuousLinearMap.sum_apply]
    exact Finset.sum_comm
  rw [split]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun e _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [placed_hilbert,PiLp.norm_toLp_single]
  exact ((T e).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y (src e)) (norm_nonneg _))

/-- The response to an arbitrary continuous input and output pair on one
chosen block, in Hilbert direct-sum notation. -/
theorem source_block {S : X → ∀ i,SectionSpace (H i)} (h : Exhausts l S)
    (a : Ready w A r) (nn : 0 ≤ r) (h₂ : ‖jointHilbert A‖ < 1)
    (i j : V) (f : H i →L[ℂ] ℂ) (u : H j) :
    Tendsto (fun x => twoPoint (S x) A (Pi.single j u) (Pi.single i f)) l
      (𝓝 (f (solve (jointHilbert A) (WithLp.toLp 2 (Pi.single j u)) i))) := by
  choose J b _ using fun k => exists_hilbertBasis ℂ (H k)
  let s : List V := Finset.univ.toList
  have hs : FullOrder s := ⟨Finset.nodup_toList _,Finset.toList_toFinset _⟩
  rw [green_hilbert ((a.rows.joint_le nn).trans_lt a.small) h₂]
  have t := a.source_limit (Pi.single j u) (Pi.single i f) nn b s hs h
  have eq (y : ∀ k,H k) : readout (Pi.single i f) y = f (y i) := by
    unfold readout
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => by
      rw [Pi.single_eq_of_ne hk,ContinuousLinearMap.zero_apply]),Pi.single_eq_same]
  rw [eq] at t
  exact t

end UV.VisitCycle

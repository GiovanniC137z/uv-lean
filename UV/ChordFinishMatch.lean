import UV.ChordFinishSource
/-! Identify the differentiated source with the physical spin matrix and
its unfiltered, absolutely convergent trace. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m : ℝ}

open scoped ComplexInnerProductSpace
variable (hd : 0<d) (m : ℝ) (b : Background)

def read (p q : Slot) : Pair →L[ℂ] ℂ :=
  (entryFunctional p q).comp (ContinuousLinearMap.snd ℂ ℂ (HSKernel Slot))
def diag : Pair →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (HSKernel Slot)

theorem read_embed (i : Fin 4) (k p q : Slot) (y : Cell hd) :
    read p q (embed hd i k y) =
      if q=k then (if p.1=i then ⟪incoming hd p.2,y⟫ else 0) else 0 := embed_entry hd i k y p q

theorem diag_embed (i : Fin 4) (k : Slot) (y : Cell hd) :
    diag (embed hd i k y) = (if k.1=i then ⟪incoming hd k.2,y⟫ else 0) := by
  change (embedFn hd i k y).1=_
  rw [embed_diag,embed_entry,if_pos rfl]

theorem read_slice (e : ℝ) (k : TorusMode) (p q : Slot) :
    read p q (slice hd m b 0 e k) =
      if q.2=k then ∑ j : Fin 4, freeDiracPropagator m (boxMomentum d k) j q.1 *
        ⟪incoming hd p.2,col hd b 0 e p.1 j k⟫ else 0 := by
  classical
  rcases p with ⟨r,l⟩
  rcases q with ⟨a,t⟩
  simp only [slice,map_sum,map_smul,smul_eq_mul,read_embed,Prod.mk.injEq]
  by_cases ht : t=k
  · subst t
    simp only [and_true,if_true,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ]
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · simp [ht]

theorem diag_slice (e : ℝ) (k : TorusMode) :
    diag (slice hd m b 0 e k) = ∑ i : Fin 4, ∑ j : Fin 4,
      freeDiracPropagator m (boxMomentum d k) j i * ⟪incoming hd k,col hd b 0 e i j k⟫ := by
  simp [slice,map_sum,map_smul,diag_embed,mul_ite]

variable {m}
theorem source_matrix (hm : 0<m) (e : ℝ) (p q : Slot) :
    matrixEntry (source hd m b e).2 p q = relativeSpinMatrix hd b.hs e m b.ha.continuous p q := by
  have value t : read p q (total hd m b 0 t) =
      ∑ j : Fin 4, freeDiracPropagator m (boxMomentum d q.2) j q.1 *
        ⟪incoming hd p.2,col hd b 0 t p.1 j q.2⟫ := by
    rw [total,(read p q).map_tsum (slice_sum hd b hm 0 t)]
    rw [tsum_eq_single q.2 (fun k hk => by rw [read_slice,if_neg (Ne.symm hk)])]
    rw [read_slice,if_pos rfl]
  change read p q (source hd m b e) = _
  rw [source,map_sub,value,value,←Finset.sum_sub_distrib,relativeSpinMatrix,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,←inner_sub_right,col_agrees,mul_comm]

theorem source_trace (hm : 0<m) (e : ℝ) :
    HasSum (fun k => ∑ i : Fin 4, relativeSpinMatrix hd b.hs e m b.ha.continuous (i,k) (i,k))
      (source hd m b e).1 := by
  have h t := diag.hasSum (slice_sum hd b hm 0 t).hasSum
  apply (h e).sub (h 0) |>.congr_fun
  intro k
  rw [diag_slice,diag_slice,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,relativeSpinMatrix,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,←inner_sub_right,col_agrees,mul_comm]

theorem source_cut_limit (hm : 0<m) (e : ℝ) :
    Tendsto (fun s : Finset TorusMode =>
      (1+spinCut (relativeSpinMatrix hd b.hs e m b.ha.continuous) s).det) atTop
      (𝓝 (restoredHS (source hd m b e))) := by
  let X := relativeSpinMatrix hd b.hs e m b.ha.continuous
  let v := source hd m b e
  have sec : Tendsto (sectionDet X) atTop (𝓝 (hsDet v.2)) := by
    have h := full_fredholm_limit _ (matrix_entry_square v.2)
    change Tendsto (sectionDet (matrixEntry v.2)) atTop (𝓝 (hsDet v.2)) at h
    rwa [show matrixEntry v.2 = X from funext fun p => funext fun q => source_matrix hd b hm e p q] at h
  let τ := fun k => ∑ i : Fin 4,X (i,k) (i,k)
  have tr (s : Finset TorusMode) : (spinCut X s).trace = ∑ k∈s,τ k := by
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_coe_sort s τ
  have trlim : Tendsto (fun s => (spinCut X s).trace) atTop (𝓝 v.1) :=
    (source_trace hd b hm e).congr (fun s => (tr s).symm)
  have restored := (Complex.continuous_exp.continuousAt.tendsto.comp trlim).mul (spin_section_limit X sec)
  apply restored.congr
  intro s
  change Complex.exp (spinCut X s).trace * ((1+spinCut X s).det*Complex.exp (-(spinCut X s).trace))=_
  rw [mul_left_comm,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

theorem source_value (hm : 0<m) (e : ℝ) :
    chordDet hd b.hs e m b.ha.continuous = restoredHS (source hd m b e) :=
  (source_cut_limit hd b hm e).limUnder_eq

end UV.RelativeSoft.Chord

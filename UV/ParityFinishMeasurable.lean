import UV.ParityFinishSpectrum

/-! The phase of the trace logarithm is measurable even through repeated
eigenvalues and nontrivial Jordan blocks. Compact root lists are used only
for measurability; the resulting phase is independent of every ordering. -/
noncomputable section
open Set Complex Matrix MeasureTheory Filter
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish
variable {n : ℕ}

theorem trace_list (A : Mat n) {f : Fin n → ℂ} (h : roots f = A.charpoly.roots) :
    (traceLog A).im = ∑ i, Complex.arg (f i) := by
  have hs (u : Fin n → ℂ) : ((roots u).map Complex.arg).sum = ∑ i, Complex.arg (u i) := by
    change ((List.ofFn u).map Complex.arg).sum = _
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [trace_im,←hs,←hs f,roots_eigen,h]

private def tube (j : ℕ) := Metric.closedBall (0:ℂ) (j+1:ℝ) ∩
  {z : ℂ | (j+1:ℝ)⁻¹ ≤ |z.im|}

private instance (j : ℕ) : CompactSpace (tube j) :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const Complex.continuous_im.abs))

private theorem tube_arg (j : ℕ) : Continuous (fun z : tube j => Complex.arg z.val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hm : z.val.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < (j+1:ℝ)⁻¹)
    z.property.2)
  exact (Complex.continuousAt_arg (Or.inr hm)).comp continuous_subtype_val.continuousAt

private theorem tube_cover (f : Fin n → ℂ) (hf : ∀ i, (f i).im ≠ 0) :
    ∃ j, ∀ i, f i ∈ tube j := by
  suffices hc : ∀ᶠ j : ℕ in atTop, ∀ i, f i ∈ tube j from hc.exists
  rw [eventually_all]
  intro i
  obtain ⟨m,hm⟩ := exists_nat_gt (max ‖f i‖ |(f i).im|⁻¹)
  filter_upwards [eventually_ge_atTop m] with j hj
  have h : max ‖f i‖ |(f i).im|⁻¹ < (j+1:ℝ) :=
    lt_of_lt_of_le hm (by linarith [show (m:ℝ) ≤ j by exact_mod_cast hj])
  refine ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (max_lt_iff.mp h).1.le,?_⟩
  exact (inv_le_comm₀ (by positivity) (abs_pos.mpr (hf i))).mpr (max_lt_iff.mp h).2.le

private def graph (A : ℝ → Mat n) (c : ℝ) (j : ℕ) :=
  {w : ℝ × (Fin n → tube j) |
    (∀ z, (Matrix.scalar _ z - A w.1).det = ∏ i, (z-(w.2 i).val)) ∧
      ∑ i, Complex.arg (w.2 i).val ≤ c}

private theorem graph_closed (A : ℝ → Mat n) (ha : Continuous A) (c : ℝ) (j : ℕ) :
    IsClosed (graph A c j) := by
  simp only [graph,setOf_and,setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro z
    apply isClosed_eq
    · exact (continuous_const.sub (ha.comp continuous_fst)).matrix_det
    · fun_prop
  · apply isClosed_le _ continuous_const
    exact continuous_finset_sum _ fun i _ =>
      (tube_arg j).comp ((continuous_apply i).comp continuous_snd)

theorem trace_measurable (A : ℝ → Mat n) (ha : Continuous A)
    (hs : ∀ x, Negative (A x) ∨ Positive (A x)) :
    Measurable (fun x => (traceLog (A x)).im) := by
  apply measurable_of_Iic
  intro c
  have he : (fun x => (traceLog (A x)).im) ⁻¹' Iic c =
      ⋃ j, Prod.fst '' graph A c j := by
    ext x
    constructor
    · intro h
      have hn (i) : (eigen (A x) i).im ≠ 0 :=
        (hs x).elim (fun h => ((im_sign _ i).1 h).ne) (fun h => ((im_sign _ i).2 h).ne')
      obtain ⟨j,hj⟩ := tube_cover (eigen (A x)) hn
      refine mem_iUnion.mpr ⟨j,⟨x,fun i => ⟨_,hj i⟩⟩,⟨(det_eq_iff _ _).mpr (roots_eigen _),?_⟩,rfl⟩
      exact (trace_im (A x)).symm.trans_le h
    · intro h
      obtain ⟨j,⟨x,f⟩,⟨hd,hf⟩,rfl⟩ := mem_iUnion.mp h
      exact (trace_list _ ((det_eq_iff (A x) (fun i => (f i).val)).mp hd)).trans_le hf
  rw [he]
  exact MeasurableSet.iUnion fun j => (isClosedMap_fst_of_compactSpace _ (graph_closed A ha c j)).measurableSet

end UV.ParityFinish

import UV.CompactRootContinuation
import UV.FinitePole

/-! The source common-baseline certificate on an arbitrary compact
connected filled region.  Its literal two-parameter affine pencil stays
invertible on the entire boundary by the stated max-norm Neumann margin.
The actual divisor count, simplicity, continuous baseline continuation
and endpoint-containment identification are consequences. -/

noncomputable section
open Set Metric Filter Complex
open scoped Topology unitInterval Matrix.Norms.L2Operator

namespace UV

abbrev BaselineParameterSquare := I × I

variable {n : Type*} [Fintype n] [DecidableEq n]

def commonBaselinePencil (K0 DX DY : ℂ → Matrix n n ℂ)
    (p : BaselineParameterSquare) (z : ℂ) : Matrix n n ℂ :=
  K0 z + ((p.1 : ℝ) : ℂ) •
    (((1 - (p.2 : ℝ) : ℝ) : ℂ) • DY z + ((p.2 : ℝ) : ℂ) • DX z)

theorem convex_matrix_perturbation_norm (X Y : Matrix n n ℂ) (t : I) :
    ‖((1 - (t : ℝ) : ℝ) : ℂ) • Y + ((t : ℝ) : ℂ) • X‖ ≤ max ‖X‖ ‖Y‖ := by
  calc
    _ ≤ ‖(((1 - (t : ℝ) : ℝ) : ℂ) • Y)‖ + ‖((t : ℝ) : ℂ) • X‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖Y‖ + (t : ℝ) * ‖X‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr t.property.2), Real.norm_of_nonneg t.property.1]
    _ ≤ (1 - (t : ℝ)) * max ‖X‖ ‖Y‖ + (t : ℝ) * max ‖X‖ ‖Y‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) t.property.1)
    _ = _ := by ring

theorem common_baseline_boundary_invertible
    {K0 DX DY : ℂ → Matrix n n ℂ} {z : ℂ}
    (h0 : (K0 z).det ≠ 0)
    (hmargin : ‖Ring.inverse (K0 z)‖ * max ‖DX z‖ ‖DY z‖ < 1)
    (p : BaselineParameterSquare) : IsUnit (commonBaselinePencil K0 DX DY p z) := by
  have hK : IsUnit (K0 z) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0)
  have hn : ‖((p.1 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg p.1.property.1]
    exact p.1.property.2
  apply pencil_neumann_unit hK
  calc
    _ ≤ ‖Ring.inverse (K0 z) *
        ((((1 - (p.2 : ℝ) : ℝ) : ℂ) • DY z) + ((p.2 : ℝ) : ℂ) • DX z)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hn
    _ ≤ ‖Ring.inverse (K0 z)‖ *
        ‖((((1 - (p.2 : ℝ) : ℝ) : ℂ) • DY z) + ((p.2 : ℝ) : ℂ) • DX z)‖ := norm_mul_le _ _
    _ ≤ ‖Ring.inverse (K0 z)‖ * max ‖DX z‖ ‖DY z‖ :=
      mul_le_mul_of_nonneg_left (convex_matrix_perturbation_norm _ _ _) (norm_nonneg _)
    _ < 1 := hmargin

theorem common_baseline_det_analytic
    {K0 DX DY : ℂ → Matrix n n ℂ} {K : Set ℂ}
    (h0 : ∀ i j, AnalyticOnNhd ℂ (fun z => K0 z i j) K)
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun z => DX z i j) K)
    (hY : ∀ i j, AnalyticOnNhd ℂ (fun z => DY z i j) K)
    (p : BaselineParameterSquare) :
    AnalyticOnNhd ℂ (fun z => (commonBaselinePencil K0 DX DY p z).det) K := by
  apply matrix_det_analyticOnNhd
  intro z hz
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact (h0 i j z hz).add (analyticAt_const.mul
    ((analyticAt_const.mul (hY i j z hz)).add (analyticAt_const.mul (hX i j z hz))))

theorem common_baseline_det_joint_continuous
    {K0 DX DY : ℂ → Matrix n n ℂ} {K : Set ℂ}
    (h0 : ∀ i j, AnalyticOnNhd ℂ (fun z => K0 z i j) K)
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun z => DX z i j) K)
    (hY : ∀ i j, AnalyticOnNhd ℂ (fun z => DY z i j) K)
    (p : BaselineParameterSquare) (z : ℂ) (hz : z ∈ K) :
    ContinuousAt (fun q : BaselineParameterSquare × ℂ =>
      (commonBaselinePencil K0 DX DY q.1 q.2).det) (p,z) := by
  have hentry (i j : n) : ContinuousAt (fun q : BaselineParameterSquare × ℂ =>
      K0 q.2 i j + ((q.1.1 : ℝ) : ℂ) *
        ((((1 - (q.1.2 : ℝ) : ℝ) : ℂ) * DY q.2 i j) + ((q.1.2 : ℝ) : ℂ) * DX q.2 i j)) (p,z) := by
    have hc0 : ContinuousAt (fun q : BaselineParameterSquare × ℂ => K0 q.2 i j) (p,z) :=
      ContinuousAt.comp (g := fun w : ℂ => K0 w i j) (f := fun q : BaselineParameterSquare × ℂ => q.2)
        (by simpa using (h0 i j z hz).continuousAt) continuousAt_snd
    have hcX : ContinuousAt (fun q : BaselineParameterSquare × ℂ => DX q.2 i j) (p,z) :=
      ContinuousAt.comp (g := fun w : ℂ => DX w i j) (f := fun q : BaselineParameterSquare × ℂ => q.2)
        (by simpa using (hX i j z hz).continuousAt) continuousAt_snd
    have hcY : ContinuousAt (fun q : BaselineParameterSquare × ℂ => DY q.2 i j) (p,z) :=
      ContinuousAt.comp (g := fun w : ℂ => DY w i j) (f := fun q : BaselineParameterSquare × ℂ => q.2)
        (by simpa using (hY i j z hz).continuousAt) continuousAt_snd
    have hl : ContinuousAt (fun q : BaselineParameterSquare × ℂ => ((q.1.1 : ℝ) : ℂ)) (p,z) := by fun_prop
    have ht : ContinuousAt (fun q : BaselineParameterSquare × ℂ => ((q.1.2 : ℝ) : ℂ)) (p,z) := by fun_prop
    have hmt : ContinuousAt (fun q : BaselineParameterSquare × ℂ => ((1 - (q.1.2 : ℝ) : ℝ) : ℂ)) (p,z) := by fun_prop
    exact hc0.add (hl.mul ((hmt.mul hcY).add (ht.mul hcX)))
  simp only [commonBaselinePencil, Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem common_baseline_unique_simple_continuation
    {K0 DX DY : ℂ → Matrix n n ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hconn : IsPreconnected K)
    (h0 : ∀ i j, AnalyticOnNhd ℂ (fun z => K0 z i j) K)
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun z => DX z i j) K)
    (hY : ∀ i j, AnalyticOnNhd ℂ (fun z => DY z i j) K)
    (hb : ∀ z ∈ frontier K, (K0 z).det ≠ 0)
    (hmargin : ∀ z ∈ frontier K,
      ‖Ring.inverse (K0 z)‖ * max ‖DX z‖ ‖DY z‖ < 1)
    (zstar : ℂ) (hzstar : zstar ∈ interior K)
    (hzero : (K0 zstar).det = 0) (hsimple : deriv (fun z => (K0 z).det) zstar ≠ 0)
    (honly : ∀ z ∈ interior K, (K0 z).det = 0 → z = zstar) :
    ∃ root : BaselineParameterSquare → ℂ, Continuous root ∧
      (∀ t : I, root (0,t) = zstar) ∧
      ∀ p, root p ∈ interior K ∧ (commonBaselinePencil K0 DX DY p (root p)).det = 0 ∧
        deriv (fun z => (commonBaselinePencil K0 DX DY p z).det) (root p) ≠ 0 ∧
        ∀ z ∈ K, (commonBaselinePencil K0 DX DY p z).det = 0 → z = root p := by
  obtain ⟨w,hw⟩ := nonempty_frontier_iff.mpr ⟨⟨zstar,interior_subset hzstar⟩,hK.ne_univ⟩
  let F : BaselineParameterSquare → ℂ → ℂ := fun p z => (commonBaselinePencil K0 DX DY p z).det
  have hF := common_baseline_det_analytic h0 hX hY
  have hboundary (p : BaselineParameterSquare) (z : ℂ) (hz : z ∈ frontier K) : F p z ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (common_baseline_boundary_invertible (hb z hz) (hmargin z hz) p)).ne_zero
  have hc := common_baseline_det_joint_continuous h0 hX hY
  have hbase : F (0,0) = fun z => (K0 z).det := by funext z; simp [F,commonBaselinePencil]
  obtain ⟨root,hcont,hroot0,hroot⟩ := compact_unique_simple_root_family hK hconn w hw
    F hF hboundary hc ((0,0) : BaselineParameterSquare) zstar hzstar
    (by simpa only [hbase] using hzero) (by simpa only [hbase] using hsimple)
    (by simpa only [hbase] using honly)
  refine ⟨root,hcont,?_,hroot⟩
  intro t
  exact ((hroot (0,t)).2.2.2 zstar (interior_subset hzstar)
    (by simpa [F,commonBaselinePencil] using hzero)).symm

theorem common_baseline_count_eq_one
    {K0 DX DY : ℂ → Matrix n n ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hconn : IsPreconnected K)
    (h0 : ∀ i j, AnalyticOnNhd ℂ (fun z => K0 z i j) K)
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun z => DX z i j) K)
    (hY : ∀ i j, AnalyticOnNhd ℂ (fun z => DY z i j) K)
    (hb : ∀ z ∈ frontier K, (K0 z).det ≠ 0)
    (hmargin : ∀ z ∈ frontier K,
      ‖Ring.inverse (K0 z)‖ * max ‖DX z‖ ‖DY z‖ < 1)
    (zstar : ℂ) (hzstar : zstar ∈ interior K)
    (hzero : (K0 zstar).det = 0) (hsimple : deriv (fun z => (K0 z).det) zstar ≠ 0)
    (honly : ∀ z ∈ interior K, (K0 z).det = 0 → z = zstar)
    (p : BaselineParameterSquare) :
    compactZeroCount (fun z => (commonBaselinePencil K0 DX DY p z).det) K = 1 := by
  obtain ⟨root,_,_,hroot⟩ := common_baseline_unique_simple_continuation
    hK hconn h0 hX hY hb hmargin zstar hzstar hzero hsimple honly
  exact compact_zero_count_of_unique_simple hK (common_baseline_det_analytic h0 hX hY p)
    (fun z hz => ((Matrix.isUnit_iff_isUnit_det _).mp
      (common_baseline_boundary_invertible (hb z hz) (hmargin z hz) p)).ne_zero)
    (root p) (hroot p).1 (hroot p).2.1 (hroot p).2.2.1
    (fun z hz => (hroot p).2.2.2 z (interior_subset hz))

/-- Once the endpoint disk is contained in the common region, every root
matched inside that disk is the unique continuation of the common baseline.
This is an actual containment implication, not an endpoint-count substitute. -/
theorem common_baseline_endpoint_identification
    {K0 DX DY : ℂ → Matrix n n ℂ} {K D : Set ℂ}
    (root : BaselineParameterSquare → ℂ)
    (hunique : ∀ p z, z ∈ K → (commonBaselinePencil K0 DX DY p z).det = 0 → z = root p)
    (hD : D ⊆ K) (zX zY : ℂ) (hXmem : zX ∈ D) (hYmem : zY ∈ D)
    (hX : (K0 zX + DX zX).det = 0) (hY : (K0 zY + DY zY).det = 0) :
    zX = root (1,1) ∧ zY = root (1,0) := by
  constructor
  · apply hunique (1,1) zX (hD hXmem)
    simpa [commonBaselinePencil] using hX
  · apply hunique (1,0) zY (hD hYmem)
    simpa [commonBaselinePencil] using hY

end UV

import UV.ZeroSpinBasis
import UV.ZeroHeatColumn
import UV.HeatLinkMassiveInverse
import UV.HeatLinkSchurFredholm

/-! Absolute summability of the columns of the full position-space
heat-link operator, in the actual cell and spin measure. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff
namespace UV.CellSpectrum

set_option maxHeartbeats 1600000

variable (D : ChordFrame) {n : ℕ}

theorem component (K : SlabKernel.Bounded (OSFourSpace × Fin n))
    (L : SlabKernel.Bounded OSFourSpace) (i j : Fin n) (c : ℂ)
    (h : ∀ x y, K.val (x,i) (y,j) = c * L.val x y) (f : Cell D) :
    project D (SlabKernel.operator (fiberLaw D n) K (injectSpin D j f)) i =
      c • (SlabKernel.operator (cellVolume D.basis) L f) := by
  let v := SlabKernel.operator (fiberLaw D n) K (injectSpin D j f)
  apply Lp.ext
  filter_upwards [project_coe D v i,
    at_spin D (SlabKernel.operator_pair_ae (fiberLaw D n) K (injectSpin D j f)) i,
    Lp.coeFn_smul c (SlabKernel.operator (cellVolume D.basis) L f),
    SlabKernel.operator_coe (cellVolume D.basis) L f] with x hx hv hc hl
  change project D v i x = _
  rw [hx,show v (x,i) = _ from hv, hc, Pi.smul_apply, hl, smul_eq_mul]
  rw [← inner_conj_symm, inject_inner, inner_conj_symm, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [project_coe D (SlabKernel.row (fiberLaw D n) K (x,i)) j,
    at_spin D (SlabKernel.row_coe (fiberLaw D n) K (x,i)) j] with y hy hr
  simp [hy,hr,h,RCLike.inner_apply,mul_assoc,mul_comm]

theorem norm_fiber (F : Fiber D n) :
    ‖F‖ ≤ ∑ i, ‖project D F i‖ := by
  have he : ‖F‖ ^ 2 = ∑ i, ‖project D F i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F, fiber_inner, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,pow_two,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => ‖project D F j‖) (fun _ _ => norm_nonneg _) hi) (norm_nonneg _)

variable {σ : ℝ} (hs : 0 < σ) (e : ℝ) {A : OSFourSpace → OSFourSpace}

theorem full_component (ha : Continuous A) (i j : Fin 4) (f : Cell D) :
    project D (fullHop D.basis hs e ha (injectSpin D j f)) i =
      scalarHop D hs e ha i j f := by
  simpa only [one_smul] using component D (fullKernel D.basis hs e ha)
    (scalarKernel D hs e ha i j) i j 1 (fun x y => (one_mul _).symm) f

theorem chiral_component (ha : Continuous A) (m : ℝ) (u : Bool) (i j : Fin 2) (f : Cell D) :
    project D (hopping u D.basis hs e m ha (injectSpin D j f)) i =
      (m : ℂ)⁻¹ • scalarHop D hs e ha (spinSlot u i) (spinSlot (!u) j) f :=
  component D (chiralKernel u D.basis hs e m ha)
    (scalarKernel D hs e ha (spinSlot u i) (spinSlot (!u) j)) i j _ (fun _ _ => rfl) f

theorem same_component (ha : Continuous A) (u : Bool) (i j : Fin 2) (f : Cell D) :
    scalarHop D hs e ha (spinSlot u i) (spinSlot u j) f = 0 := by
  apply Lp.ext
  filter_upwards [SlabKernel.operator_coe (cellVolume D.basis)
    (scalarKernel D hs e ha (spinSlot u i) (spinSlot u j)) f,
    Lp.coeFn_zero ℂ 2 (cellVolume D.basis)] with x hx hz
  rw [scalarHop, hx, hz]
  simp [scalarKernel,endpoint_same D.basis hs]

theorem full_column_sum (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) :
    Summable (fun k => ‖fullHop D.basis hs e ha.continuous (spinBasis D 4 k)‖) := by
  classical
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_,summable_of_finite_support (Set.toFinite _)⟩
  intro j
  have h := summable_sum (s := Finset.univ)
    (fun i _ => summable_hop D hs e i j ha hp)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [spin_basis_vector]
  simpa only [full_component] using
    norm_fiber D (fullHop D.basis hs e ha.continuous (injectSpin D j (cellBasis D k)))

end UV.CellSpectrum
import UV.ZeroCellBasis
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Finite spin multiplicity on the original position cell. The scalar
Fourier basis and all coordinate inclusions are kept in physical L². -/

noncomputable section
open MeasureTheory Set Submodule UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace
namespace UV.CellSpectrum

set_option maxHeartbeats 1100000

variable (D : ChordFrame) {n : ℕ}

def fiberLaw (n : ℕ) := (cellVolume D.basis).prod (Measure.count : Measure (Fin n))

instance fiber_finite (n : ℕ) : IsFiniteMeasure (fiberLaw D n) := by
  unfold fiberLaw
  infer_instance

abbrev Fiber (n : ℕ) := Lp ℂ 2 (fiberLaw D n)

theorem at_spin {p : OSFourSpace × Fin n → Prop} (h : ∀ᵐ x ∂fiberLaw D n, p x)
    (i : Fin n) : ∀ᵐ x ∂cellVolume D.basis, p (x,i) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ hx => Measure.ae_count_iff.mp hx i

theorem slice_mem (F : Fiber D n) (i : Fin n) :
    MemLp (fun x => F (x,i)) 2 (cellVolume D.basis) := by
  have he := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hm : Measurable (fun x => F (x,i)) :=
    (Lp.stronglyMeasurable F).measurable.comp (measurable_id.prodMk measurable_const)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (Measure.ae_count_iff.mp (Integrable.prod_left_ae he) i)

def project (F : Fiber D n) (i : Fin n) : Cell D := (slice_mem D F i).toLp _

theorem project_coe (F : Fiber D n) (i : Fin n) :
    ∀ᵐ x ∂cellVolume D.basis, project D F i x = F (x,i) := (slice_mem D F i).coeFn_toLp

theorem project_injective (F G : Fiber D n) (h : ∀ i, project D F i = project D G i) : F = G := by
  apply Lp.ext
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable F).measurable (Lp.stronglyMeasurable G).measurable)).mpr ?_
  have hi (i : Fin n) : ∀ᵐ x ∂cellVolume D.basis, F (x,i) = G (x,i) := by
    filter_upwards [project_coe D F i,project_coe D G i] with x hx hy
    rw [← hx,← hy,h]
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact Measure.ae_count_iff.mpr hx

def injectSpin (i : Fin n) (f : Cell D) : Fiber D n :=
  (((Lp.memLp f).comp_fst (Measure.count : Measure (Fin n))).indicator
    (show MeasurableSet {p : OSFourSpace × Fin n | p.2 = i} from
      measurable_snd (measurableSet_singleton i))).toLp _

theorem inject_coe (i : Fin n) (f : Cell D) :
    ∀ᵐ p ∂fiberLaw D n, injectSpin D i f p = if p.2 = i then f p.1 else 0 := by
  have hm := ((Lp.memLp f).comp_fst (Measure.count : Measure (Fin n))).indicator
    (show MeasurableSet {p : OSFourSpace × Fin n | p.2 = i} from
      measurable_snd (measurableSet_singleton i))
  filter_upwards [hm.coeFn_toLp] with p hp
  change hm.toLp _ p = _
  rw [hp]
  simp [Set.indicator]

theorem project_inject (i j : Fin n) (f : Cell D) :
    project D (injectSpin D i f) j = if j = i then f else 0 := by
  apply Lp.ext
  filter_upwards [project_coe D (injectSpin D i f) j,at_spin D (inject_coe D i f) j,
    Lp.coeFn_zero ℂ 2 (cellVolume D.basis)] with x hx hy hz
  rw [hx, hy]
  by_cases h : j = i
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,hz,Pi.zero_apply]

theorem fiber_inner (F G : Fiber D n) :
    ⟪F,G⟫ = ∑ i, ⟪project D F i,project D G i⟫ := by
  rw [L2.inner_def]
  conv_lhs => unfold fiberLaw
  rw [integral_prod_symm _ (L2.integrable_inner (𝕜 := ℂ) F G), integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [project_coe D F i,project_coe D G i] with x hx hy
  rw [hx,hy]

theorem inject_inner (i : Fin n) (f : Cell D) (F : Fiber D n) :
    ⟪injectSpin D i f,F⟫ = ⟪f,project D F i⟫ := by
  rw [fiber_inner]
  rw [Finset.sum_eq_single i]
  · rw [project_inject,if_pos rfl]
  · intro j _ hji
    rw [project_inject,if_neg hji,inner_zero_left]
  · simp

def spinVector (n : ℕ) (k : Fin n × TorusMode) := injectSpin D k.1 (cellBasis D k.2)

theorem spin_orthonormal (n : ℕ) : Orthonormal ℂ (spinVector D n) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [spinVector, inject_inner, project_inject]
  by_cases h : i = j
  · subst j
    simp [orthonormal_iff_ite.mp (cellBasis D).orthonormal]
  · simp [h]

theorem spin_complete (n : ℕ) : (span ℂ (range (spinVector D n)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro F hF
  change F = 0
  apply project_injective
  intro i
  apply (cellBasis D).repr.injective
  ext k : 2
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← inject_inner, ← inject_inner, inner_zero_right]
  exact hF (spinVector D n (i,k)) (subset_span (mem_range_self _))

def spinBasis (n : ℕ) : HilbertBasis (Fin n × TorusMode) ℂ (Fiber D n) :=
  HilbertBasis.mkOfOrthogonalEqBot (spin_orthonormal D n) (spin_complete D n)

theorem spin_basis_vector (k : Fin n × TorusMode) :
    spinBasis D n k = injectSpin D k.1 (cellBasis D k.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (spin_orthonormal D n) (spin_complete D n)) k

end UV.CellSpectrum

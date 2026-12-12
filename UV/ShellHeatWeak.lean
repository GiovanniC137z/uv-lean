import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The ball heat kernel in weak Neumann form. We use ordinary volume,
so the kernel relative to normalized volume has an extra ball volume.
Only radial space-time tests about arbitrary centers are needed. The
boundary coefficient 1+|z-y|²-|y|² is 2⟪z,z-y⟫ on the unit sphere. -/
noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def B (n : ℕ) := closedBall (0:V n) 1
def μ (n : ℕ) : Measure (V n) := volume.restrict (B n)
instance (n : ℕ) : IsFiniteMeasure (μ n) :=
  ⟨by rw [μ,Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩

variable {n : ℕ}
theorem memB {x : V n} : x ∈ B n ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff
theorem aeB (n : ℕ) : ∀ᵐ z ∂μ n, z ∈ B n := ae_restrict_mem measurableSet_closedBall

structure Test (T : ℝ) where
  F : ℝ → ℝ → ℝ
  time : ℝ → ℝ → ℝ
  first : ℝ → ℝ → ℝ
  second : ℝ → ℝ → ℝ
  dt : ∀ s ∈ Icc 0 T, ∀ q, HasDerivAt (fun u => F u q) (time s q) s
  dx : ∀ s ∈ Icc 0 T, ∀ q, HasDerivAt (F s) (first s q) q
  dxx : ∀ s ∈ Icc 0 T, ∀ q, HasDerivAt (first s) (second s q) q
  regular : ∀ g ∈ ({F,time,first,second} : Set (ℝ → ℝ → ℝ)),
    ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ)

variable {T : ℝ}

def Test.heat (J : Test T) (n : ℕ) (s q : ℝ) :=
  J.time s q + 2*n*J.first s q + 4*q*J.second s q

def pairing (p : ℝ → V n → V n → ℝ) (x y : V n) (J : Test T) (s : ℝ) :=
  if s = 0 then J.F 0 (‖x-y‖^2) else ∫ z, p s x z * J.F s (‖z-y‖^2) ∂μ n

/-- A conservative symmetric heat kernel of the unit ball. Positive-time
values can be extended continuously outside the closed ball by radial
projection. All identities only use points of the closed ball. -/
structure Neumann (n : ℕ) where
  p : ℝ → V n → V n → ℝ
  measurable : Measurable (fun z : ℝ × V n × V n => p z.1 z.2.1 z.2.2)
  cont : ContinuousOn (fun z : ℝ × V n × V n => p z.1 z.2.1 z.2.2) (Ioi 0 ×ˢ univ)
  pos : ∀ s > 0, ∀ x y, 0 ≤ p s x y
  sym : ∀ s > 0, ∀ x ∈ B n, ∀ y ∈ B n, p s x y = p s y x
  mass : ∀ s > 0, ∀ x ∈ B n, (∫ z, p s x z ∂μ n) = 1
  semigroup : ∀ s > 0, ∀ r > 0, ∀ x ∈ B n, ∀ y ∈ B n,
    p (s+r) x y = ∫ z, p s x z * p r z y ∂μ n
  area : Measure (V n)
  boundary : ∀ᵐ z ∂area, ‖z‖ = 1
  initial : ∀ T > 0, ∀ x ∈ B n, ∀ y ∈ B n, ∀ J : Test T,
    ContinuousOn (pairing p x y J) (Icc 0 T)
  green : ∀ T > 0, ∀ x ∈ B n, ∀ y ∈ B n, ∀ J : Test T, ∀ s ∈ Ioo 0 T,
    HasDerivAt (pairing p x y J)
      ((∫ z, p s x z * J.heat n s (‖z-y‖^2) ∂μ n) -
       (∫ z, p s x z * (1+‖z-y‖^2-‖y‖^2) * J.first s (‖z-y‖^2) ∂area)) s

variable (K : Neumann n) {x y : V n}

theorem Neumann.spatial {s : ℝ} (hs : 0 < s) : Continuous (fun z : V n × V n => K.p s z.1 z.2) :=
  K.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs,mem_univ _⟩)

theorem int {f : V n → ℝ} (hf : Continuous f) : Integrable f (μ n) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem Neumann.lower_test (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T)
    (J : Test T) (h : ∀ s ∈ Ioo 0 T, ∀ q ≥ 0, 0 ≤ J.heat n s q)
    (b : ∀ s ∈ Ioo 0 T, ∀ q ≥ 0, J.first s q ≤ 0) :
    J.F 0 (‖x-y‖^2) ≤ ∫ z, K.p T x z * J.F T (‖z-y‖^2) ∂μ n := by
  have hd := K.green T ht x hx y hy J
  have mono : MonotoneOn (pairing K.p x y J) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (K.initial T ht x hx y hy J)
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    apply sub_nonneg.mpr
    refine le_trans (b:=0) (integral_nonpos fun z => ?_) (integral_nonneg fun z => ?_)
    · have hq : 0 ≤ 1+‖z-y‖^2-‖y‖^2 := by
        nlinarith [memB.mp hy, norm_nonneg y, sq_nonneg ‖z-y‖]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (K.pos s hs.1 _ _) hq) (b s hs _ (sq_nonneg _))
    exact mul_nonneg (K.pos s hs.1 _ _) (h s hs _ (sq_nonneg _))
  simpa [pairing,ht.ne'] using mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le

theorem Neumann.upper_test (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T)
    (J : Test T) (h : ∀ s ∈ Ioo 0 T, ∀ q ≥ 0, J.heat n s q ≤ 0)
    (b : ∀ s ∈ Ioo 0 T, ∀ q ≥ 0, 0 ≤ J.first s q) :
    (∫ z, K.p T x z * J.F T (‖z-y‖^2) ∂μ n) ≤ J.F 0 (‖x-y‖^2) := by
  have hd := K.green T ht x hx y hy J
  have mono : AntitoneOn (pairing K.p x y J) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (K.initial T ht x hx y hy J)
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    apply sub_nonpos.mpr
    refine le_trans (b:=0) (integral_nonpos fun z => ?_) (integral_nonneg fun z => ?_)
    · exact mul_nonpos_of_nonneg_of_nonpos (K.pos s hs.1 _ _) (h s hs _ (sq_nonneg _))
    · have hq : 0 ≤ 1+‖z-y‖^2-‖y‖^2 := by
        nlinarith [memB.mp hy, norm_nonneg y, sq_nonneg ‖z-y‖]
      exact mul_nonneg (mul_nonneg (K.pos s hs.1 _ _) hq) (b s hs _ (sq_nonneg _))
  simpa [pairing,ht.ne'] using mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le

end UV.ShellHeat

import UV.ZeroKuboRates
import Mathlib.MeasureTheory.Integral.Average

/-! The finite proof chooses one translate of each cubature. The determinant applies to a single common translate, while conjugations may depend on the root. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {D : Rates} {M : Mesh I}
    {A B C : Mat I}

structure Sized (D : Rates) (M : Mesh I) (A : Mat I) : Prop where
  skew : Skew A
  below : Below A (bare D M)

def pureGauge (p : I → ℂ) := ∀ i, conj (p i)= -p i

def Anchored (D : Rates) (M : Mesh I) (A B C : Mat I) (Q : Table I) :=
  ∃ p : I → ℂ, pureGauge p ∧
    (∀ i j,‖(twist p B-A) i j‖^2≤bare D M i j*Q i j) ∧
    (∀ i j,‖(twist (-p) C-A) i j‖^2≤bare D M i j*Q i j) ∧
    Below ((twist p B-A)+(twist (-p) C-A)) Q

theorem rooted_gap (hK : Row M 1 D.K) (ha : Sized D M A)
    (hb : Sized D M B) (hc : Sized D M C) {Q : Table I}
    (h : Anchored D M A B C Q) (o : I) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖gap A B C t o o‖≤limitTable (dressed D M) (bare D M) Q o o := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := h
  have hq : pureGauge (-p) := fun i => by rw [Pi.neg_apply,map_neg,hp i]
  have ia := below_R M D.K0 hK D.b0 D.s0.le D.s1 D.pert ha.below ha.skew ht
  have ib := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hb.below hb.skew hp ht
  have ic := phase_budget M D.K0 hK D.b0 D.s0.le D.s1 D.pert hc.below hc.skew hq ht
  rw [←gap_twist hb.skew hc.skew p (-p) hp hq]
  exact bound_gap ha.skew (twist_skew p hb.skew hp) (twist_skew (-p) hc.skew hq)
    ht ia ib ic ha.below.nonneg h₁ h₂ h₃ o o

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {L : ℝ} {W : I → Y → Table I}
theorem one_shift (hp : ν ≠ 0) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ)
    (hw : ∀ i, Budget ν M (D.s/2) i L (W i)) :
    ∃ y,(∑ i,limitTable (dressed D M) (bare D M) (W i y) i i)≤4*rate D*L := by
  let f (i : I) (y : Y) := limitTable (dressed D M) (bare D M) (W i y) i i
  have h (i : I) : Integrable (f i) ν ∧ (∫ y,f i y ∂ν)≤ rate D*L*M.r i^2 :=
    integrated_bound (paid_dressed D M hH) (mirror_dressed D M)
      (paid_pair D M hH) (mirror_pair D M) (hw i)
  obtain ⟨y,hy⟩ := exists_le_average hp (integrable_finset_sum Finset.univ
    (f:=f) (fun i _ => (h i).1))
  refine ⟨y,hy.trans ?_⟩
  rw [average_eq,smul_eq_mul,integral_finset_sum _ (fun i _ => (h i).1)]
  haveI : NeZero ν := ⟨hp⟩
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (h i).2))
    (inv_nonneg.mpr measureReal_nonneg)).trans_eq
  rw [←Finset.mul_sum,hs]
  have hn : ν.real univ ≠ 0 := measureReal_univ_ne_zero
  field_simp
  ring

theorem shift_estimate (hp : ν ≠ 0) (hK : Row M 1 D.K) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ) (hw : ∀ i, Budget ν M (D.s/2) i L (W i))
    {U V X : Y → Mat I}
    (h : ∀ y,Sized D M (U y) ∧ Sized D M (V y) ∧ Sized D M (X y) ∧
      ∀ i, Anchored D M (U y) (V y) (X y) (W i y)) :
    ∃ y, |radial (V y) 1+radial (X y) 1-2*radial (U y) 1|≤4*rate D*L := by
  obtain ⟨y,hy⟩ := one_shift hp hH hs hw
  obtain ⟨ha,hb,hc,hh⟩ := h y
  exact ⟨y,(reduce_central ha.skew hb.skew hc.skew
    (fun _ ht i => rooted_gap hK ha hb hc (hh i) i ht)).trans hy⟩

end UV.SlabPhoton.FiniteHop

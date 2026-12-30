import UV.MovingSeamMaxMarkov

/-! Telescoping and summation by parts on the same grid, with deterministic amplitude at the left endpoint. Only values on the time slab are bounded. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

structure Weight (T : ℝ) where
  h : ℝ → ℝ
  d : ℝ → ℝ
  diff : ∀ t, HasDerivAt h (d t) t
  smooth : Continuous d
  bound : ∀ t ∈ Icc (0:ℝ) T, |h t| ≤ 1

def atNode (T : ℝ) (m : ℕ) (u : ℝ → ℝ) (i : ℕ) := u (stamp T m false i)

def sumIncr (h u : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, h i * (u (i+1)-u i)

theorem summation (h u : ℕ → ℝ) (k : ℕ) :
    sumIncr h u k =
      h k*u k - h 0*u 0 - ∑ i ∈ Finset.range k, (h (i+1)-h i)*u (i+1) := by
  unfold sumIncr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

theorem stamp_zero (T : ℝ) (m : ℕ) : stamp T m false 0 = 0 := by simp [stamp]

theorem stamp_succ (T : ℝ) (m i : ℕ) :
    stamp T m false (i+1) - stamp T m false i = tick T m := by
  simp [stamp,tick]
  ring

theorem stamp_count (T : ℝ) (m k : ℕ) : (k:ℝ) * tick T m = stamp T m false k := by
  simp [stamp,tick]
  ring

namespace Weight
variable (h : Weight T)

theorem continuous : Continuous h.h :=
  continuous_iff_continuousAt.mpr fun x => (h.diff x).continuousAt

theorem has_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ‖h.d t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.smooth.continuousOn (s:=Icc 0 T))
  exact ⟨|C|,abs_nonneg _,fun t ht => (hC t ht).trans (le_abs_self _)⟩

def rate := h.has_bound.choose

theorem rate_nn : 0 ≤ h.rate := h.has_bound.choose_spec.1

theorem rate_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : ‖h.d t‖ ≤ h.rate :=
  h.has_bound.choose_spec.2 _ ht

theorem step (ht : 0 < T) (m : ℕ) {i : ℕ} (hi : i < 2^m) :
    |atNode T m h.h (i+1)-atNode T m h.h i| ≤ h.rate * tick T m := by
  have he := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h.diff t).hasDerivWithinAt) h.rate_bound
    (stamp_mem ht m false hi.le) (stamp_mem ht m false (Nat.succ_le_of_lt hi))
  rwa [stamp_succ,Real.norm_eq_abs,Real.norm_of_nonneg (tick_pos ht m).le] at he

end Weight

end UV.MovingChargedDepth.Maximal

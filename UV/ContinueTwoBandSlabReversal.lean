import UV.ContinueTwoBandWilsonReversal
import UV.ContinueTwoBandFourierSlab
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Rev

/-! Reverse the two-band vacuum polygon with the carrier and spatial
coordinates reindexed separately. The carrier sign reverses on every
interval, including the lower band. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace UV.SectorPlane

theorem twoBand_onsite_transport_reverse (φ : TwoBandPoint → ℝ) (q t s : ℝ) (x : Spatial) :
    twoBandOnsiteTransport φ q s t x = conj (twoBandOnsiteTransport φ q t s x) := by
  simp only [twoBandOnsiteTransport,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_sub,map_sub]
  congr 1
  ring

private theorem temporal_reverse (φ : TwoBandPoint → ℝ) (m q : ℝ) (o : Bool)
    (t s : ℝ) (x y z : Spatial) (hne : t ≠ s) :
    twoBandSlabTemporalFactor (!o) φ m q (s,x) (t,y) =
      -conj (twoBandSlabTemporalFactor o φ m q (t,x) (s,z)) := by
  rw [twoBandSlabTemporalFactor,twoBandSlabTemporalFactor]
  simp only [twoBand_onsite_transport_reverse φ q t s x,map_mul,Complex.conj_ofReal]
  let bandOrientation := fun (b : Bool) (u v : ℝ) => if b then (if v ≤ u then (1:ℝ) else 0) else (if u < v then -1 else 0)
  change ((bandOrientation (!o) s t * Real.exp (-m * |s-t|):ℝ) : ℂ) * _ = -(((bandOrientation o t s * Real.exp (-m*|t-s|) : ℝ):ℂ)*_)
  have h : (bandOrientation (!o) s t) = -(bandOrientation o t s) := by
    set_option linter.unusedSimpArgs false in
      cases o <;> rcases lt_or_gt_of_ne hne with h|h <;>
        simp [bandOrientation,h,h.le,not_le.mpr h,not_lt.mpr h.le]
  rw [h,abs_sub_comm s t]
  push_cast
  ring

private abbrev Idx (n : ℕ) := Fin (2*n+2)
private def revTime {n : ℕ} (i : Idx n) := i.rev+1
private theorem rev_next {n : ℕ} (i : Idx n) : (i+1).rev+1 = i.rev := by
  apply Fin.ext
  have hb := i.isLt
  simp only [Fin.val_add,Fin.val_rev,Fin.val_one]
  by_cases h : i.val+1 < 2*n+2
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1=2*n+2 := by omega
    rw [he,Nat.mod_self]
    simp only [zero_add]
    rw [show 2*n+2-1+1=2*n+2 by omega, Nat.mod_self]; omega

private theorem rev_slot {n : ℕ} (i : Idx n) :
    decide (i.val%2=0) = !(decide (i.rev.val%2=0)) := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  by_cases h : i.val%2=0
  all_goals simp [h]; omega

/-- Time at each reversed vertex is taken from the far end of its old
vertical link. Space is taken from its near end. -/
def twoBandReversePolygon {n : ℕ} (v : Idx n → TwoBandPoint) (i : Idx n) : TwoBandPoint :=
  ((v (revTime i)).1,(v i.rev).2)

private def timeWord {n : ℕ} (φ : TwoBandPoint → ℝ) (m q : ℝ)
    (v : Idx n → TwoBandPoint) (i : Idx n) :=
  twoBandSlabTemporalFactor (!(decide (i.val%2=0))) φ m q (v i) (v (i+1))

private def spaceWord {n : ℕ} (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (q g σ L₁ L₂ L₃ : ℝ) (v : Idx n → TwoBandPoint) (i : Idx n) :=
  twoBandPeriodizedHop A q g σ L₁ L₂ L₃ (v (i+1)).1 (v i).2 (v (i+1)).2

/-- Pointwise conjugation of the complete signed polygon away from
coincident neighboring times. Upper and lower phases use the same
periodic real spatial connection. -/
theorem twoBand_polygon_reverse {n : ℕ} (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x))
    (v : Idx n → TwoBandPoint) (ht : ∀ i, (v i).1 ≠ (v (i+1)).1) :
    let K := fun w : Idx n → TwoBandPoint =>
      ∏ i, timeWord φ m q w i * spaceWord A q g σ L₁ L₂ L₃ w i
    K (twoBandReversePolygon v) = conj (K v) := by
  intro K
  let τ := timeWord φ m q v
  let W := spaceWord A q g σ L₁ L₂ L₃ v
  have hτ (i : Idx n) : timeWord φ m q (twoBandReversePolygon v) i = -conj (τ i.rev) := by
    unfold timeWord τ twoBandReversePolygon revTime
    rw [rev_next,rev_slot i]
    exact temporal_reverse φ m q _ _ _ _ _ _ (ht i.rev)
  have hW (i : Idx n) : spaceWord A q g σ L₁ L₂ L₃ (twoBandReversePolygon v) i =
      conj (W ((i+1).rev)) := by
    unfold W spaceWord twoBandReversePolygon revTime
    simp only [rev_next]
    exact twoBand_periodized_hop_hermitian A q g σ L₁ L₂ L₃ _ (hp _) _ _
  have htprod : (∏ i : Idx n, conj (τ i.rev)) = ∏ i, conj (τ i) :=
    Equiv.prod_comp Fin.revPerm (fun i : Idx n => conj (τ i))
  have hwprod : (∏ i : Idx n, conj (W ((i+1).rev))) = ∏ i, conj (W i) :=
    Equiv.prod_comp ((Equiv.addRight (1:Idx n)).trans Fin.revPerm) (fun i => conj (W i))
  change (∏ i, _ * _) = conj (∏ i, τ i * W i)
  simp_rw [hτ,hW,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [Finset.prod_neg,htprod,hwprod]
  simp [Fintype.card_fin,pow_add,pow_mul]

def twoBandSlabPolygon (n : ℕ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ) (v : Idx n → TwoBandPoint) : ℂ :=
  ∏ i, twoBandSlabHopKernel (!(decide (i.val%2=0))) A φ m q g σ L₁ L₂ L₃ (v i) (v (i+1))

theorem twoBand_slab_polygon_reverse (n : ℕ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ L₁ L₂ L₃ : ℝ)
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x))
    (v : Idx n → TwoBandPoint) (ht : ∀ i, (v i).1 ≠ (v (i+1)).1)
    (hx : ∀ i, (v i).2 ∈ twoBandTorusCell L₁ L₂ L₃) :
    let F := twoBandSlabPolygon n A φ m q g σ L₁ L₂ L₃
    F (twoBandReversePolygon v) = conj (F v) := by
  intro F
  have he (w : Idx n → TwoBandPoint) (hw : ∀ i, (w i).2 ∈ twoBandTorusCell L₁ L₂ L₃) :
      F w = ∏ i, timeWord φ m q w i * spaceWord A q g σ L₁ L₂ L₃ w i := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [twoBandSlabHopKernel,hw,and_self,if_true,twoBandDirectedSlabHop,timeWord,
      spaceWord,twoBandSlabTemporalFactor]
    rw [twoBand_periodized_hop_hermitian A q g σ L₁ L₂ L₃ _ (hp _) (w i).2 (w (i+1)).2]
    simp
  rw [he (twoBandReversePolygon v) (fun i => hx i.rev),he v hx]
  exact twoBand_polygon_reverse A φ m q g σ L₁ L₂ L₃ hp v ht

end UV.SectorPlane

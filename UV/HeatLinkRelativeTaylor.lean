import UV.HeatLinkLogSewing

/-! Literal Taylor trace of the relative charged logarithm. Polarize
first in one label, leaving every other source present in the base.
A coefficient containing the chosen label receives no contribution
from that base. In the square-free jet the ratio increment has square
zero, so every positive truncation order gives the same coefficient. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical
namespace UV.HeatLinkMarks.Log
open Soft
variable {r : ℕ} {σ m : ℝ}

def without (i : Fin r) (m σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (T : J r) (k : K) : M :=
  if i∈T then 0 else source m σ u p T k

def relative (i : Fin r) (m σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (k : K) : Mat r :=
  lift p (source m σ u p) k * Ring.inverse (lift p (without i m σ u p) k)

def negativeLogTaylor (N : ℕ) (A : Mat r) : Mat r :=
  ∑ j ∈ Finset.range N, (((-1:ℝ)^(j+1))/(j+1:ℝ)) • ((A-1)^(j+1))

private theorem polarized_absent (i : Fin r) (m σ : ℝ)
    (u : Fin r → UnitVector K) (p : Q r) (T : J r) (hi : i∉T) (k : K) :
    polarized i σ u p m T k=0 := by
  apply Finset.sum_eq_zero
  intro S _
  simp [marked,hi]

private theorem omit_lift (i : Fin r) (m σ : ℝ)
    (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    lift p (without i m σ u p) k =
      lift p (source m σ u p) k - lift p (marked i σ u p) k := by
  apply Matrix.ext
  intro T S
  by_cases hi : i∈T\S
  · have hn : T\S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩
    simp [lift,without,marked,source,hi,hn]
  · simp [lift,without,marked,hi]

private theorem square_zero_ratio {A : Type*} [Ring A] (D B Y : A)
    (hu : IsUnit D) (hy : Y = B * Ring.inverse D) (h2 : Y*Y=0) :
    IsUnit (D-B) ∧ D * Ring.inverse (D-B) = 1+Y := by
  have he : D-B=(1-Y)*D := by
    rw [sub_mul,one_mul,hy,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
  have h : (1-Y)*(1+Y)=1 := by rw [sub_mul,one_mul,mul_add,mul_one,h2,add_zero,add_sub_cancel_right]
  have h' : (1+Y)*(1-Y)=1 := by rw [add_mul,one_mul,mul_sub,mul_one,h2,sub_zero,sub_add_cancel]
  let y : Aˣ := ⟨1-Y,1+Y,h,h'⟩
  have hu' : IsUnit (1-Y) := ⟨y,rfl⟩
  have hb : IsUnit (D-B) := by rw [he]; exact hu'.mul hu
  refine ⟨hb,?_⟩
  apply hb.mul_right_cancel
  rw [mul_assoc,Ring.inverse_mul_cancel _ hb,mul_one,he,←mul_assoc,h',one_mul]

theorem relative_square_zero (i : Fin r) (hm : 0<m) (hσ : 0<σ)
    (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    let Y := lift p (polarized i σ u p m) k
    IsUnit (lift p (without i m σ u p) k) ∧ relative i m σ u p k = 1+Y ∧ Y*Y=0 := by
  intro Y
  have h2 : Y*Y=0 := by
    unfold Y
    rw [←lift_mul]
    apply Matrix.ext
    intro T S
    rw [Matrix.zero_apply,lift]
    split
    · apply Finset.sum_eq_zero
      intro U _
      by_cases hi : i∈U
      · rw [polarized_absent i m σ u p _ (by simp [hi]),zero_mul]
      · rw [polarized_absent i m σ u p U hi,mul_zero]
    · rfl
  have hu : IsUnit (lift p (source m σ u p) k) := by
    rw [source_lift m hσ]
    exact (marked_source_inverse_unit hm σ u p k).2.1
  have he : Y = lift p (marked i σ u p) k * Ring.inverse (lift p (source m σ u p) k) := by
    rw [←inverse_lift hm hσ]
    exact lift_mul ..
  rw [relative,omit_lift]
  have h := square_zero_ratio _ _ _ hu he h2
  exact ⟨h.1,h.2,h2⟩

/-- A literal negative trace-log series, evaluated before integrating the
carrier, gives the distinguished polarized derivative at every order. -/
theorem relative_taylor_entry (i : Fin r) (hm : 0<m) (hσ : 0<σ)
    (u : Fin r → UnitVector K) (p : Q r) (k : K) (N : ℕ) (hn : 0<N) :
    tr (negativeLogTaylor N (relative i m σ u p k)) =
      -(polarized i σ u p m Finset.univ k).trace := by
  obtain ⟨_,he,h2⟩ := relative_square_zero i hm hσ u p k
  rw [negativeLogTaylor,he,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [tr,lift_top]
  · intro j _ hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    let A := lift p (polarized i σ u p m) k
    rw [add_sub_cancel_left,pow_succ A,pow_succ A,mul_assoc,h2,mul_zero,smul_zero]

def taylorVertex (m σ e : ℝ) (i : Fin r) (u : Fin r → UnitVector K) (p : Q r) : ℂ :=
  ((e^r * ((2*π)^4)⁻¹ * ∏ j,exp (-(σ*‖p j‖)) : ℝ):ℂ) *
    ∫ k,tr (negativeLogTaylor r (relative i m σ u p k))

theorem taylorVertex_eq (i : Fin r) (hm : 0<m) (hσ : 0<σ) (e : ℝ)
    (u : Fin r → UnitVector K) (p : Q r) :
    taylorVertex m σ e i u p = polarizedLogVertex σ m e i u p := by
  unfold taylorVertex polarizedLogVertex logTrace
  simp_rw [relative_taylor_entry i hm hσ u p _ r (Nat.zero_lt_of_lt i.isLt),integral_neg]

theorem taylorVertex_each_leg (hr : 0<r) (hσ : 0<σ) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ (e : ℝ) (i : Fin r) (u : Fin r → UnitVector K) (p : Q r),
      (∑ j,p j)=0 →
      ‖taylorVertex m σ e i u p‖ ≤ C*|e|^r * ∏ j,softLeg σ (p j) := by
  obtain ⟨C,hC,H⟩ := polarizedLogVertex_each_leg hr hσ hm
  refine ⟨C,hC,fun e i u p hp => ?_⟩
  rw [taylorVertex_eq i hm hσ]
  exact H e i u p hp

end UV.HeatLinkMarks.Log

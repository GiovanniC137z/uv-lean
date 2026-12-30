import UV.RaySplit

/-! Finite signed linear test by induction on support. The weights may have either sign. Only the proposed common lower bound must be nonnegative. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


variable {A : ι → EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ} {x y : EuclideanSpace ℝ (Fin L)}


theorem test (hA : faithful A) (h : ι → ℝ) {m : ℝ} (hm : 0≤m)
    (hmin : ∀ x∈directions A,m ≤ g A h x) (x : E) : m*‖x‖ ≤ g A h x := by
  suffices H : ∀ n : ℕ,∀ v,(support A v).card=n → m*‖v‖ ≤ g A h v from H _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hn
    by_cases hv : v=0
    · simp [hv,g]
    by_cases hl : line A v
    · exact on_lines A h hmin v hv hl
    obtain ⟨a,b,w,hab,hu,hz,habs⟩ := split_exists hA hv hl
    rw [←hn] at ih
    have hs : g A h (b • v-w)+g A h (w-a • v)=(b-a)*g A h v := by
      rw [g,g,g,←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_add,habs]
      ring
    have he : (b • v-w)+(w-a • v)=(b-a) • v := by rw [sub_smul]; abel
    have H := norm_add_le (b • v-w) (w-a • v)
    rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hab.le)] at H
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    rw [mul_left_comm,←hs]
    exact (mul_le_mul_of_nonneg_left H hm).trans (by
      rw [mul_add]
      exact add_le_add (ih _ hu _ rfl) (ih _ hz _ rfl))

theorem directions_nonempty [Nonempty (Fin L)] (hA : faithful A) :
    (directions A).Nonempty := by
  by_contra hn
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have h := test hA (fun _ => 0) zero_le_one (fun x hx => (hn ⟨x,hx⟩).elim) v
  simp [g,hv] at h

end UV.RayMargin

import UV.FurtherResidualCertificate

/-! Signed linear residual on a scalar routing space. The null-line condition is intrinsic to the vanishing rows of the candidate direction. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


variable (A : ι → EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ) (h : ι → ℝ)

def g (x : E) := ∑ i,h i*|A i x|
def faithful := ∀ x,(∀ i,A i x=0) → x=0
def line (x : E) := ∀ y,(∀ i,A i x=0 → A i y=0) → ∃ s : ℝ,y=s • x
def directions : Set E := {x | ‖x‖=1 ∧ line A x}
def support (x : E) : Finset ι := by classical exact Finset.univ.filter (fun i => A i x ≠ 0)

theorem support_mem (x : E) (i : ι) : i∈support A x ↔ A i x≠0 := by
  classical
  simp [support]

theorem hom (s : ℝ) (x : E) : g A h (s • x)=|s| * g A h x := by
  simp [g,abs_mul,Finset.mul_sum,mul_left_comm]

omit [Fintype ι] in
theorem normalized (x : E) (hx : x≠0) (hl : line A x) :
    ‖x‖⁻¹ • x ∈ directions A := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨by simp [norm_smul,hn.ne'],?_⟩
  intro y hy
  obtain ⟨s,rfl⟩ := hl y (fun i hi => hy i (by simp [hi]))
  exact ⟨s*‖x‖,by rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]⟩

theorem on_lines {a : ℝ} (hmin : ∀ x∈directions A, a≤g A h x)
    (x : E) (hx : x≠0) (hl : line A x) : a*‖x‖≤g A h x := by
  have H := hmin _ (normalized A x hx hl)
  rw [hom,abs_inv,abs_norm,←div_eq_inv_mul] at H
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp H

theorem drops (x y : E) (hsub : ∀ i,A i x=0 → A i y=0)
    (i : ι) (hi : A i x≠0) (hz : A i y=0) :
    (support A y).card < (support A x).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact (support_mem A x j).mpr (fun h => (support_mem A y j).mp hj (hsub j h))
  intro H
  exact (support_mem A y i).mp (H ((support_mem A x i).mpr hi)) hz

end UV.RayMargin

import UV.ContinueRelativeSpectralResolvent
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Full carrier domains. An unbounded operator is represented by its linear map
from the original domain into the ambient Hilbert space. -/
noncomputable section
open Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.CarrierBackground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Submodule ℂ H} {S : R →ₗ[ℂ] H}

/-- The negative adjoint graph equals the graph on the same domain. -/
def skew (S : R →ₗ[ℂ] H) :=
  ∀ y z : H, (∀ x : R, ⟪S x,y⟫ = -⟪(x:H),z⟫) ↔ ∃ w : R, (w:H)=y ∧ S w=z

theorem skew_inner (hs : skew S) (x y : R) :
    ⟪S x,(y:H)⟫ = -⟪(x:H),S y⟫ := (hs _ _).mpr ⟨y,rfl,rfl⟩ x

theorem closed (hs : skew S) {x : ℕ → R} {y z : H}
    (hy : Tendsto (fun n => (x n:H)) atTop (𝓝 y)) (hz : Tendsto (fun n => S (x n)) atTop (𝓝 z)) :
    ∃ w : R, (w:H)=y ∧ S w=z := by
  apply (hs _ _).mp
  intro a
  exact tendsto_nhds_unique ((tendsto_const_nhds (x:=S a)).inner (𝕜:=ℂ) hy)
    (((tendsto_const_nhds (x:=(a:H))).inner (𝕜:=ℂ) hz).neg.congr (fun n => (skew_inner hs a (x n)).symm))

def shift (S : R →ₗ[ℂ] H) (m : ℝ) := (m:ℂ) • R.subtype + S

theorem lower (hs : skew S) {m : ℝ} (hm : 0<m) (x : R) :
    ‖x‖ ≤ ‖shift S m x‖ / m := by
  apply UV.RelativeSpectrum.skew_shift_resolvent_bound hm
    (show shift S m x=(m:ℂ) • (x:H)+S x from rfl)
  have h := congrArg Complex.re (skew_inner hs x x)
  rw [Complex.neg_re] at h
  have e : ⟪S x,(x:H)⟫.re=⟪(x:H),S x⟫.re := inner_re_symm (𝕜:=ℂ) _ _
  linarith

end UV.CarrierBackground

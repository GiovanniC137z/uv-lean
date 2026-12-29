import UV.HeatLinkContactProduct
import UV.HeatLinkContactCauchy

/-! Dimension-free bounds for composing a real source with a holomorphic function. Each complex derivative halves the available radius. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {r P Q : Connection b → ℝ} {n : ℕ}
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

def charge : ℕ → ℝ → ℝ
  | 0,_ => 1
  | k+1,C => 1+2^k*charge k (2*C)*2*C

theorem charge_ge {C : ℝ} (h : 0 ≤ C) (k : ℕ) : 1 ≤ charge k C := by
  induction k generalizing C with
  | zero => exact le_rfl
  | succ k ih =>
    rw [charge]
    have p := zero_le_one.trans (ih (C:=2*C) (by positivity))
    exact le_add_of_nonneg_right (by positivity)

theorem compose {g : E → G} {u : Connection b → E} {A C : ℝ}
    (nr : ∀ B, 0 ≤ r B) (ha : 0 < A) (hc : 0 ≤ C)
    (hg : ContDiff ℂ ∞ g) (bg : ∀ x y, ‖y-u x‖ ≤ A → ‖g y‖ ≤ P x)
    (d : ∀ B, Along u B)
    (bd : ∀ B, Book r n (fun _ => A*C*r B) (diff u B)) :
    Book r n (fun x => charge n C*P x) (g ∘ u) := by
  induction n generalizing G g A C P with
  | zero =>
    intro x
    simp only [charge,one_mul]
    exact bg x _ (by simpa using ha.le)
  | succ n ih =>
    have lim (x : Connection b) : ‖g (u x)‖ ≤ P x := bg x _ (by simpa using ha.le)
    have nn (x : Connection b) : 0 ≤ P x := (norm_nonneg _).trans (lim x)
    have dg := hg.differentiable (by simp)
    refine ⟨fun x => (lim x).trans (le_mul_of_one_le_left (nn x) (charge_ge hc _)),fun B => ?_⟩
    obtain ⟨du,ax⟩ := cascade dg (d B)
    refine ⟨ax,?_⟩
    rw [du]
    have sub (B : Connection b) :
        Book r n (fun _ => A/2 * (2*C)*r B) (diff u B) := by
      rw [show A/2*(2*C)=A*C by ring]
      exact (bd B).lower
    have inner := ih (G:=E →L[ℂ] G) (P:=fun x => P x/(A/2)) (g:=fderiv ℂ g)
      (A:=A/2) (C:=2*C) (by positivity) (by positivity) (hg.fderiv_right (by simp))
      (fun x y hy => half_ball dg ha (bg x) y hy) sub
    refine (inner.apply nr (bd B).lower).mono nr (fun x => ?_)
    rw [charge]
    have u0 := mul_nonneg (nn x) (nr B)
    field_simp
    nlinarith only [u0]


end UV.SlabPhoton.Contact

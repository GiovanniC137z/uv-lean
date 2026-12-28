import UV.ZeroMassTrace

/-! A free spectator adds its scalar shell frequency to the positive root. Square the resulting operator on the full mass domain. The correction to the sum of the bare square and the unspectated interaction is exactly twice the spectator frequency times the recoil operator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap q g : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (hχ : ‖χ‖=1)
  (hq : 0≤q) (a : ℝ) {x y u : E}

def Massive.sumRoot (q a : ℝ) (x y : E) :=
  D.root q x (y-(a:ℂ) • x)

def Massive.cluster (q a : ℝ) (x z : E) :=
  ∃ w,D.sumRoot q a x w ∧ D.sumRoot q a w z

include hq

theorem Massive.sum_square (h : D.graph x y) (hu : D.root q x u) :
    D.cluster q a x (y+(q:ℂ) • x+(2*(a:ℂ)) • u+(a:ℂ)^2 • x) := by
  have hh : D.graph x (y+(q:ℂ) • x-(q:ℂ) • x) := by rw [add_sub_cancel_right]; exact h
  obtain ⟨v,hv,hv'⟩ := (D.root_square hq _ _).mpr hh
  have he : v=u := D.radical_inj _ (hv.trans hu.symm)
  rw [he] at hv'
  refine ⟨u+(a:ℂ) • x,by rw [sumRoot,add_sub_cancel_right]; exact hu,?_⟩
  have hw :
      y+(q:ℂ) • x+(2*(a:ℂ)) • u+(a:ℂ)^2 • x-(a:ℂ) • (u+(a:ℂ) • x) =
        y+(q:ℂ) • x+(a:ℂ) • u := by module
  unfold sumRoot root
  rw [hw,map_add,map_smul,show D.radical q (y+(q:ℂ) • x)=u from hv',
    show D.radical q u=x from hu]

include hχ

theorem Massive.one_partition (h : D.graph x y) :
    ∃ z,D.cluster q a x z ∧
      (D.coupled χ hg).cluster q a x
        (z+charge χ g x+((2*a:ℝ):ℂ) • D.recoil χ hg q x) := by
  obtain ⟨u,v,hu,hv,he⟩ := D.square_difference χ hg hχ hq h
  have h' : (D.coupled χ hg).graph x (y+charge χ g x) := by
    change D.graph x (y+charge χ g x-charge χ g x)
    rwa [add_sub_cancel_right]
  refine ⟨_,D.sum_square hq a h hu,?_⟩
  rw [←he,Complex.ofReal_mul,Complex.ofReal_ofNat]
  convert (D.coupled χ hg).sum_square hq a h' hv using 1
  module

end UV.MassShell
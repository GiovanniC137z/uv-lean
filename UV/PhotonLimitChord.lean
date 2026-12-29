import UV.PhotonLimitCell

/-! A bounded-above midpoint convex function on a nonnegative interval lies below every chord. Doubling the displacement towards the farther endpoint avoids any separate continuity assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison


structure Growth (f:ℝ→ℝ) (C:ℝ):Prop where
  upper:∀ x,0≤x→f x≤C*(1+x)
  mid:∀ x y,0≤x→0≤y→2*f ((x+y)/2)≤f x+f y

namespace Growth
variable {f:ℝ→ℝ} {C:ℝ} (h:Growth f C)
include h
theorem nonpos (a b:ℝ) (l:0≤a) (u:a≤b) (s:f a≤0) (t:f b≤0):
    ∀ x∈Icc a b,f x≤0:=by
  let D:=f '' Icc a b
  have m:BddAbove D:=by
    refine ⟨|C| *(1+b),?_⟩
    rintro _ ⟨x,⟨p,q⟩,rfl⟩
    exact (h.upper x (l.trans p)).trans
      (mul_le_mul (le_abs_self _) (add_le_add_left q _) (by linarith) (abs_nonneg _))
  have y (x:ℝ) (k:x∈Icc a b):f x≤sSup D:=le_csSup m ⟨x,k,rfl⟩
  have r:sSup D≤sSup D/2:=by
    apply csSup_le (s:=D) ⟨f a,a,left_mem_Icc.mpr u,rfl⟩
    rintro _ ⟨x,⟨p,q⟩,rfl⟩
    rcases le_total (2*x) (a+b) with j|j
    · have e:=h.mid a (2*x-a) l (by linarith)
      rw [show (a+(2*x-a))/2=x by ring] at e
      linarith [y (2*x-a) ⟨by linarith,by linarith⟩]
    have e:=h.mid (2*x-b) b (by linarith) (by linarith)
    rw [show (2*x-b+b)/2=x by ring] at e
    linarith [y (2*x-b) ⟨by linarith,by linarith⟩]
  exact fun x k=>(y x k).trans (by linarith)

theorem chord {a b x:ℝ} (l:0≤a) (p:a≤x) (q:x≤b):
    (b-a)*f x≤(b-x)*f a+(x-a)*f b:=by
  let g:=fun x=>(b-a)*f x-((b-x)*f a+(x-a)*f b)
  let A:=(b-a)*C+f a-f b
  let B:=(b-a)*C-b*f a+a*f b
  have e:Growth g (|A|+|B|):=by
    constructor
    · intro t z
      dsimp [g]
      have r:=mul_le_mul_of_nonneg_left (h.upper t z) (sub_nonneg.mpr (p.trans q))
      have m:=mul_le_mul_of_nonneg_right (le_abs_self A) z
      have n:=le_abs_self B
      have k:=mul_nonneg (abs_nonneg B) z
      have j:=abs_nonneg A
      dsimp [A,B] at *
      linarith only [r,m,n,k,j]
    intro r t u v
    dsimp [g]
    linarith only [mul_le_mul_of_nonneg_left (h.mid r t u v)
      (sub_nonneg.mpr (p.trans q))]
  exact sub_nonpos.mp (e.nonpos a b l (p.trans q) (by simp [g]) (by simp [g]) x ⟨p,q⟩)

end Growth
end UV.PhotonLimit

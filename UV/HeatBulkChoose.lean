import UV.HeatBulkGrid

/-! The charge cost is fourth order uniformly in every finite mesh. The choice of translate depends on the test, with no dependence on the background sample. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop UV.BoundedHop
variable {R a M:ℝ} {hr:0<R}
variable {F:Ω→Sign→Connection (frame hr)} {B:Connection (frame hr)}
  {G H:Ω→Sign→Connection (frame hr)} (ha:0<a) (hb:Spaced (frame hr))
  (h:Clocks μ M F) (e:ℝ)
  (hp:∀ x s z,(G x s).A z=(F x s).A z+B.A z)
  (hn:∀ x s z,(H x s).A z=(F x s).A z-B.A z)
variable {I:Type} {ε m n:ℝ} (P:Partition (frame hr) ε I)
    (hm:0<m) (hg:0<n) (he:n=m/cushion a M)


def cost (a:ℝ) {n:ℝ} (hg:0<n):=256*(4*totalRate (chooseRates (2*a) hg))*budgetConstant (2*a) hg

theorem cost_nn (a:ℝ) {n:ℝ} (hg:0<n):0≤cost a hg:=
  mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (totalRate_nonneg _)))
    (budget_nn hg _)

include h ha hb hm hg he hp hn in
theorem at_grid [Fintype I] [DecidableEq I] (r:ε≤1) {U:ℝ} (d:Controlled B U):
    ∃ y,∃ w:Ω→ℝ,Integrable w μ ∧ (∫ x,w x ∂μ)≤cost a hg*e^4*U ∧
        ∀ᵐ x ∂μ, |mixed (trial (grid P a m e y F) (grid P a m e y G) (grid P a m e y H) x)|≤w x:=by
  let D:=chooseRates (2*a) hg
  have t:Row (mesh P) 1 D.K:=mesh_row P (by norm_num) r
  have u:Row (mesh P) (D.s/2) D.H:=mesh_row P (half_pos D.s0) r
  have s (y:V) (x:Ω) (i:Sign):Sized D (mesh P) (grid P a m e y F x i) ∧
      Sized D (mesh P) (grid P a m e y G x i) ∧ Sized D (mesh P) (grid P a m e y H x i):=
    ⟨enlarged P ha hm hg e hb h.nn he y (F x i),enlarged P ha hm hg e hb h.nn he y (G x i),
      enlarged P ha hm hg e hb h.nn he y (H x i)⟩
  rw [show cost a hg*e^4*U=e^2*(256*(4*totalRate D*(budgetConstant (2*a) hg*e^2*U))) by
    unfold cost D;ring]
  apply select (D:=D) (cell_ne (frame hr)) u (mesh_total P)
    (mark_budget P hg e (by positivity) hb d) (sq_nonneg _)
  · exact fun y x i=>⟨(s y x i).1.skew,(s y x i).2.1.skew,(s y x i).2.2.skew⟩
  intro y i
  have z:pureGauge (axis P e B y i):=by intro j;simp [axis,pivot,angle]
  exact ⟨_,z,assemble t u z (s y) (grid_charged ha hb h e hp hn P hm hg he y i)⟩

end Fluctuation
end UV.HeatBulk

import UV.PhotonLimitCutMatch

/-! Each oriented half depends only on its own length and background, even when glued to a different length. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)
variable {I:Type} (u:I→ℝ) (A:I→I→Background R)
  (b:∀ i,0≤u i) (a:Aligned u A) (M:Model false)

include a b
theorem pair_left (i j:I):M.halved (pair hr hs q g u A (M.T/2) i j)
    false (single hr hs q g u A (M.T/2) i):=by
  intro t z x y
  have p:t<M.T/2:=z.2
  have e:t∈span (width (u i) (u j)) (M.T/2-splitTime (u i) (u j)) ↔
      t∈span (u i) (M.T/2):=by
    simp only [span,mem_Ioo,width,splitTime]
    constructor <;> intro l <;> constructor <;> linarith [b i,b j]
  simp only [pair,single,switched,Model.foldTime,Bool.false_eq_true,if_false]
  split <;> rename_i w
  · rw [if_pos (And.intro (e.mp w.1) w.2),show t-(M.T/2-splitTime (u i) (u j))=splitTime (u i) (u j)-(M.T/2-t) by ring,
      show t-M.T/2= -(M.T/2-t) by ring]
    exact Same.eq _ _ _ _ (a.left i j _ (sub_pos.mpr p)) _ _ _
  exact (if_neg (fun h=>w ⟨e.mpr h.1,h.2⟩)).symm

theorem pair_right (i j:I):M.halved (pair hr hs q g u A (M.T/2) i j)
    true (single hr hs q g u A (M.T/2) j):=by
  intro t z x y
  have p:t<M.T/2:=z.2
  have e:M.T-t∈span (width (u i) (u j)) (M.T/2-splitTime (u i) (u j)) ↔
      t∈span (u j) (M.T/2):=by
    simp only [span,mem_Ioo,width,splitTime]
    constructor <;> intro l <;> constructor <;> linarith [b i,b j]
  simp only [pair,single,switched,Model.foldTime,if_true]
  split <;> rename_i w
  · rw [if_pos (And.intro (e.mp w.1) w.2),show M.T-t-(M.T/2-splitTime (u i) (u j))=splitTime (u i) (u j)+(M.T/2-t) by ring,
      show t-M.T/2= -(M.T/2-t) by ring]
    exact Same.eq _ _ _ _ (a.right i j _ (sub_pos.mpr p)) _ _ _
  exact (if_neg (fun h=>w ⟨e.mpr h.1,h.2⟩)).symm

end Sew
end UV.PhotonLimit

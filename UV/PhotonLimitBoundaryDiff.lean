import UV.PhotonLimitBoundary
import UV.PhotonLimitPositiveCS

/-! Moving the empty endpoint controls both real and imaginary parts of the intervening Weyl amplitude. Both orientations use the same normalized matrix. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Sew
theorem transpose {I:Type} [Fintype I] {K:I→I→ℂ} (h:Good K):Good (fun i j=>K j i):=by
  intro z
  rw [Finset.sum_comm]
  simpa only [starRingEnd_self_apply,mul_comm] using h (fun i=>conj (z i))

def readSide (b:Bool) (A:Face S) (u v:ℝ):ℂ:=
  if b then S.adjusted u v (Face.blank S) A else S.adjusted v u A (Face.blank S)

theorem displacement (b:Bool) (A:Face S) {x y v:ℝ} (a:0≤x) (l:0≤y) (e:0≤v):
    ‖S.readSide b A x v-S.readSide b A y v‖^2≤2-2*S.gain x y:=by
  have h:=S.adjusted_good ![x,y,v]
    (by intro i;fin_cases i <;> first | exact a | exact l | exact e)
    ![Face.blank S,Face.blank S,A]
  cases b
  · have m:=(transpose h).difference (S.unit v A)
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      empty,gain_self,gain_symm S y x,Complex.add_re,Complex.sub_re,Complex.ofReal_re] at m
    exact m.trans (by linarith)
  have m:=h.difference (S.unit v A)
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    empty,gain_self,gain_symm S y x,Complex.add_re,Complex.sub_re,Complex.ofReal_re] at m
  exact m.trans (by linarith)

end Cell
end UV.PhotonLimit

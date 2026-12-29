import UV.PhotonLimitSplitCompare

/-! Evaluation on a finite joint panel in either the time basis or the original signal space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable (d:Panel) (z:Triple) (i:d.1) (j:Port)

def listen:Pack→ₗ[ℝ]ℝ where
  toFun v:=⟪signal (cut d z.1) i j,hub v⟫+
    ⟪signal (cut d z.2.1) i j,lhs v⟫+⟪signal (cut d z.2.2) i j,rhs v⟫
  map_add' v w:=by simp [hub,lhs,rhs,inner_add_right];ring
  map_smul' r v:=by simp [hub,lhs,rhs,real_inner_smul_right];ring

theorem hear (x:Sample) (v:Deck) (f:Pack→Signal):
    ∑ i:d.1,∑ j:Port,⟪signal (cut d x) i j,f (v i j)⟫=
      SlabPhoton.cylinder (window d) (coord v f) x:=by
  rw [SlabPhoton.cylinder,window,Finset.sum_map,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [signal,sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_comm _ _

theorem screen (n:ℕ) (v:Deck):
    emit n v z=∑ i:(panels n).1,∑ j:Port,listen (panels n) z i j (v i j):=by
  simp only [listen,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_add_distrib,hear]
  rfl

theorem hear_atom (c:ℝ) {k:ℝ} (hk:0<k) (s:ℝ) (b:Bool):
    listen d z i j (atom hk c j.2 b s)=
      let x:=if b then z.2.2 else z.2.1
      match j.2 with
      | none=>⟪signal (cut d x) i j,flipGate s⟫
      | some _=>⟪signal (cut d z.1) i j,spine hk s⟫+⟪signal (cut d x) i j,fresh hk s⟫:=by
  rcases j with ⟨r,_|l⟩ <;> cases b <;> simp [listen,atom,expand,hub,lhs,rhs]

end Join
end UV.PhotonLimit

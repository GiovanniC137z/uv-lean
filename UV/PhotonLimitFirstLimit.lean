import UV.PhotonLimitStationary

/-! First thermodynamic limit and centered Maxwell comparison. Any countable list needed for the spatial extraction keeps the fourth-moment tail control. -/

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

theorem prepare {C:ℝ} (hC:0≤C)
    (hb:(∑' k,price S.m S.σ S.g S.R k)≤C) (e:52192*C*S.q^2<1) (v:ℕ→Input):
    ∃ D:S.TimeLimit,Maxwell D.P (52192*C*S.q^2) D.A ∧
      ∀ i,Tail D.P (D.A (v i)) (allowance (52192*C*S.q^2) (‖v i‖^2)):=by
  obtain ⟨r,h,P,A,x,b,p,t⟩:=long_slab S.pos S.ha S.hs S.hg S.hr S.q hC hb e
    (fun j:ℕ=>(j:ℝ)) v
  let D:S.TimeLimit:={
    T:=fun n=>r n
    pos:=fun _=>Nat.cast_nonneg _
    large:=tendsto_natCast_atTop_atTop.comp h.tendsto_atTop
    P:=P
    A:=x
    matchesAll:=fun u=>(b u).tracks }
  exact ⟨D,p,t⟩

end Cell
end UV.PhotonLimit

import UV.ZeroKuboPhysicalRates
import UV.ZeroKuboRecover

/-! For equal oriented data up to a common translation, the two physical log determinants agree. Cubature translations are allowed to differ before taking the exact limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop Matrix
namespace Charge
variable {a e f:ℝ} {b:Frame} {F G:Connection b} {d:V}
  (h:∀ p z,e*line F.A p z=f*line G.A (p+d) z)

include h in
theorem entry_shift (ha:0<a) (x y:V) (i j:Fin 4):
    endpointSpin b a e F.A x y (i,j)=endpointSpin b a f G.A (x+d) (y+d) (i,j):=by
  rw [entry_sum b ha,entry_sum b ha,add_sub_add_right_eq_sub]
  apply tsum_congr
  intro w
  unfold liftedEntry chordPhase
  unfold line at h
  rw [h]

include h in
theorem transport (hb:Spaced b) (ha:0<a) (m:ℝ):
    logAt ha e m F=logAt ha f m G:=by
  classical
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs using fun l=>exists_partition b (show 0<ε l by unfold ε;positivity)
  let P:=fun l=>Classical.choice (hs l)
  have t:=recover_log hb ha e m F P hε (fun _=>0)
  have u:=recover_log hb ha f m G P hε (fun _=>d)
  refine tendsto_nhds_unique (Filter.Tendsto.congr ?_ t) u
  intro l
  suffices model (P l) 0 e F.A a m=model (P l) d f G.A a m by rw [this]
  ext i j:1
  rw [model_entry _ _ _ F,model_entry _ _ _ G,entry_shift h ha]
  simp [sample]

theorem rescale (hb:Spaced b) (ha:0<a) (e m t:ℝ) (u:∀ p,F.A p=t • G.A p):
    logAt ha e m F=logAt ha (e*t) m G:=by
  apply transport (d:=0) _ hb
  intro x z
  simp only [line,u,real_inner_smul_right,intervalIntegral.integral_const_mul,add_zero,mul_assoc]

theorem move (hb:Spaced b) (ha:0<a) (e m:ℝ) (u:∀ p,F.A p=G.A (p+d)):
    logAt ha e m F=logAt ha e m G:=by
  apply transport (d:=d) _ hb
  intro x z
  simp only [line,u,add_right_comm x d]

end Charge
end UV.HeatBulk

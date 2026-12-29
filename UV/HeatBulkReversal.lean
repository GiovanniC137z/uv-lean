import UV.HeatBulkClifford
import UV.HeatBulkSigned
import UV.ZeroKuboRecover

/-! Conjugating all oriented links under reversal of the physical connection, first on finite matrices, then on the actual Fredholm determinant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop Matrix
namespace Charge
variable {a:ℝ} {b:Frame} {F G:Connection b} (h:∀ p,G.A p= -F.A p)

include h
theorem lift (e a:ℝ) (x v:V) (i j:Fin 4):
    conj (liftedEntry a e F.A x v i j)=
      sign i*liftedEntry a e G.A x v (Fin.rev i) (Fin.rev j)*sign j:=by
  have b:chordPhase e G.A x v=conj (chordPhase e F.A x v):=by
    simp only [chordPhase,h,inner_neg_right,intervalIntegral.integral_neg,←Complex.exp_conj,
      map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,Complex.ofReal_neg,neg_mul]
  rw [liftedEntry,liftedEntry,map_mul,b,kernel]
  ring

theorem entry (ha:0<a) (e:ℝ) (x y:V) (i j:Fin 4):
    conj (endpointSpin b a e F.A x y (i,j))=
      sign i*endpointSpin b a e G.A x y (Fin.rev i,Fin.rev j)*sign j:=by
  have t:=(endpoint_entry_limit b ha e F.A x y i j).map (starRingEnd ℂ) Complex.continuous_conj
  simp only [Function.comp_def,lift h] at t
  exact t.unique (((endpoint_entry_limit b ha e G.A x y (Fin.rev i) (Fin.rev j)).mul_left _).mul_right _)

theorem grid {I:Type} [Fintype I] [DecidableEq I] {ε:ℝ}
    (P:Partition b ε I) (ha:0<a) (e m:ℝ) (y:V):
    radial (model P y e F.A a m) 1=radial (model P y e G.A a m) 1:=by
  apply signed_radial _ _ (Equiv.prodCongr (Equiv.refl I) Fin.revPerm)
    (fun i=>sign i.2) (fun _=>square _)
  intro i j
  rw [model_entry P y e F,model_entry P y e G,map_mul,Complex.conj_ofReal,entry h ha]
  change (factor P m i j:ℂ)*(sign i.2*_ *sign j.2)=sign i.2*
    ((factor P m i j:ℂ)*endpointSpin b a e G.A (sample P y i.1)
    (sample P y j.1) (Fin.rev i.2,Fin.rev j.2))*sign j.2
  ring

theorem even (hb:Spaced b) (ha:0<a) (e m:ℝ):logAt ha e m F=logAt ha e m G:=by
  classical
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs using fun l=>exists_partition b (show 0<ε l by unfold ε;positivity)
  let P:=fun l=>Classical.choice (hs l)
  have t:=recover_log hb ha e m F P hε (fun _=>0)
  have u:=recover_log hb ha e m G P hε (fun _=>0)
  refine tendsto_nhds_unique (Filter.Tendsto.congr ?_ t) u
  exact fun l=>grid h (P l) ha e m 0

end Charge
end UV.HeatBulk

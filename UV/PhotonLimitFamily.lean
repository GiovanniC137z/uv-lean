import UV.PhotonLimitPacket
import UV.PhotonLimitSampleFree

/-! A common second extraction retains the first time-limit law and its slab sequences, with one fixed material system and one weak-charge constant. -/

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


open Parameters

structure Family (P:Parameters) (C q:ℝ) where
  bound:P.Budget C
  small:δ C q<1
  S:ℕ→Cell
  system:∀ n,S n=P.boxAt q (S n).R (S n).hr
  large:Tendsto (fun n=>(S n).R) atTop atTop
  D:∀ n,(S n).TimeLimit
  cmp:∀ n,Maxwell (D n).P (δ C q) (D n).A
  law:Law
  chain:Chart (fun n=>(D n).P) law Basis
  X:Probe→law.H
  reads:∀ z,chain.Match (fun n=>(D n).A ((S n).sample z)) (X z)

theorem tail_le {P:Law} {x:P.H} {a b:ℝ} (h:Tail P x a) (e:a≤b):Tail P x b:=by
  intro t
  obtain ⟨v,w,u⟩:=h t
  exact ⟨v,w,u.trans (div_le_div_of_nonneg_right e (quota_pos _).le)⟩

theorem allowance_le {δ a b:ℝ} (p:δ<1) (e:a≤b):allowance δ a≤allowance δ b:=by
  have :0<1-δ:=by linarith
  unfold allowance risk
  gcongr


end Cell
end UV.PhotonLimit

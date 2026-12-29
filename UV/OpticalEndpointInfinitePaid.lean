import UV.OpticalEndpointInfiniteClosed

/-! Restore exactly one spatial half-price at each physical mark. Pairing is a permutation on each side, including self-contractions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {Y : Type} [MeasurableSpace Y] {l r : List (Fin n)} {ν : Measure Y}

abbrev frequencies (n : ℕ) (ν : Measure Y) := (tuples (volume : Measure ℝ) n).prod ν

theorem paired {F : K.Base × Y→ℂ} (h : K.Diagram l r ν F)
    (u : exactList l) (v : exactList r) :
    ∃ P : Power, ∀ p : K.Path,K.M.inside p→∀ x : X,
      (∫⁻ q,‖F ((p,x,q.1),q.2)‖ₑ ∂frequencies n ν)≤K.cost.pay P p := by
  obtain ⟨_,Q,b⟩:=h
  refine ⟨(Power.const 2 (by norm_num)).times (Q.times (K.pr.raise n)),?_⟩
  intro p hp x
  rw [pay_times,pay_times,pay_const,pay_raise,ENNReal.ofReal_ofNat]
  exact (lintegral_prod_le _).trans ((b p hp x).2.finish u v)

def factor (e : Bool) (x : X) (i : Fin n) :=
  unitEnd (K.M.slice n) (K.openAt e i) ‖K.k x i‖

def scales (e : Bool) (x : X) (l : List (Fin n)) :=
  (l.map (K.factor e x)).prod

theorem scales_append (e : Bool) (x : X) (l r : List (Fin n)) :
    K.scales e x (l++r)=K.scales e x l*K.scales e x r := by
  rw [scales,scales,scales,List.map_append,List.prod_append]

theorem scales_full (e : Bool) (x : X) (a : exactList l) :
    K.scales e x l=∏ i,K.factor e x i := by
  refine ((List.Perm.map (K.factor e x) a).prod_eq).trans ?_
  rw [List.map_ofFn,List.prod_ofFn]
  rfl

def weight (x : X) :=
  ∏ i,ContinuousLoop.price (K.M.slice n) (K.openAt false i) (K.openAt true i) ‖K.k x i‖

theorem weight_m : Measurable K.weight :=
  Finset.measurable_prod _ (fun i _=>(ContinuousLoop.price_m _ _ _).comp (K.k_m i).norm)

theorem weight_nn (x : X) : 0≤K.weight x :=
  Finset.prod_nonneg fun _ _=>ContinuousLoop.price_nn _ _ _ (norm_nonneg _)

theorem scales_exact (x : X) (a : exactList l) (b : exactList r) :
    K.scales false x l*K.scales true x r=K.weight x := by
  rw [K.scales_full _ _ a,K.scales_full _ _ b,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ _=>unit_end_pair _ _ _ (norm_nonneg _))

end Fiber

end ContinuousLoop

end UV.OpticalMoment

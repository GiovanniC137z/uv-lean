import UV.PhotonLimitSplitPath
import UV.PhotonLimitSplitCost
import UV.PhotonLimitCompareLimit

/-! The comparison relation is stable under adding any lifted polygon. The same white variables occur in the insertion and in the vacuum action. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R a:ℝ} (hr:0<R) (ha:0<a) (c:ℝ)

open Comparison
def Relation (v:ℕ→Sheet Triple) (w:Sheet Sample):Prop:=
  (∀ n k (P:Vacuum.Path k) x,(v n).j k (P,x)=emit n (path hr a c P) x) ∧
  (∀ k (P:Vacuum.Path k), (fun x=>w.j k (P,x))=ᵐ[white Key]
    (whiteMap canonical (probe hr ha P):Sample→ℝ)) ∧
  ∃ d u,Fits hr c d u ∧ (∀ n x,(v n).p x=emit n d x) ∧
    w.p=ᵐ[white Key] (whiteMap canonical u:Sample→ℝ)

theorem emit_lim {d:Deck} {u:Input} (e:Fits hr c d u):
    Tendsto (fun n=>∫ x,character (emit n d x) ∂noise) atTop
      (𝓝 (∫ x,character (whiteMap canonical u x) ∂white Key)):=by
  have a:(∫ x,character (whiteMap canonical u x) ∂white Key)=
      (exp (-(‖u‖^2)/2):ℂ):=by
    have h:=white_character u (slot_sum u).summable 1
    rw [(slot_sum u).tsum_eq] at h
    rw [Complex.ofReal_exp]
    simpa only [one_pow,neg_mul,one_mul] using h
  simp only [emit_char,a]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((e.panel_cost.neg.div_const (2:ℝ)).rexp)

theorem stable:Stable noise (white Key) (Relation hr ha c) where
  base v w h:=by
    obtain ⟨d,u,e,r,s⟩:=h.2.2
    simp_rw [r]
    rw [integral_congr_ae (s.mono (fun _ l=>congrArg character l))]
    exact emit_lim hr c e
  shift v w h k P r:=by
    obtain ⟨d,u,e,a,b⟩:=h.2.2
    let t:=probe hr ha P
    refine ⟨h.1,h.2.1,_,_,e.add ((path_ok hr ha c P).smul r),?_,?_⟩
    · intro n x
      simp only [Sheet.shift,a,h.1,emit_add,emit_smul]
    rw [map_add,map_smul]
    filter_upwards [b,h.2.1 k P,Lp.coeFn_add (whiteMap canonical u) (r • whiteMap canonical t),
      Lp.coeFn_smul r (whiteMap canonical t)] with x f g l i
    rw [l,Pi.add_apply,i,Pi.smul_apply]
    exact congrArg₂ (·+·) f (congrArg (r*·) g)

end Join
end UV.PhotonLimit

import UV.PhotonLimitSpacePair
import UV.PhotonLimitCompareLimit
import UV.PhotonLimitSplitPath

/-! Full Gaussian comparison for a common quadrature change of every Wilson insertion and every external source. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}
open Comparison
variable {a:ℝ} (ha:0<a) (K:Mode→ℂ)

def circleRead (n:ℕ) (u:Input) (x:Sample):ℝ:=
  SlabPhoton.cylinder (trunc n) (rotate K u) x

theorem circle_add (n:ℕ) (u v:Input) (t:ℝ) (x:Sample):
    circleRead K n (u+t • v) x=circleRead K n u x+t*circleRead K n v x:=by
  change SlabPhoton.cylinder _ (rotate K ((u:Sample)+t • (v:Sample))) _=_
  simp only [rotate_add,rotate_smul,circleRead,SlabPhoton.cylinder,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

def Paired (v:ℕ→Sheet Sample) (w:Sheet Sample):Prop:=
  (∀ n k (P:Vacuum.Path k) x,(v n).j k (P,x)=circleRead K n (Join.probe hr ha P) x) ∧
  (∀ k (P:Vacuum.Path k), (fun x=>w.j k (P,x))=ᵐ[white Key]
    (whiteMap canonical (Join.probe hr ha P):Sample→ℝ)) ∧
  ∃ u,(∀ n x,(v n).p x=circleRead K n u x) ∧ w.p=ᵐ[white Key] (whiteMap canonical u:Sample→ℝ)

theorem stable (p:∀ k,‖K k‖=1):Stable (white Key) (white Key) (Paired hr ha K) where
  base v w h:=by
    obtain ⟨u,l,s⟩:=h.2.2
    simp_rw [l]
    rw [integral_congr_ae (s.mono (fun _ l=>congrArg character l))]
    have e (n:ℕ):(∫ x,character (circleRead K n u x) ∂white Key)=
        Complex.exp ((-SlabPhoton.cost (trunc n) u/2:ℝ):ℂ):=by
      have t:=white_cylinder (window (panels n)) (rotate K u) 1
      rw [rotate_cost K _ _ p] at t
      simpa only [one_pow,neg_mul,one_mul] using t
    have r:=white_character u (slot_sum u).summable 1
    simp only [one_pow,one_mul] at r
    simp_rw [e]
    rw [show (∫ x,character (whiteMap canonical u x) ∂white Key)=_ from r]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((((slot_sum u).summable.hasSum.comp trunc_limit).neg.div_const (2:ℝ))))
  shift v w h k P r:=by
    obtain ⟨u,e,b⟩:=h.2.2
    let t:=Join.probe hr ha P
    refine ⟨h.1,h.2.1,u+r • t,?_,?_⟩
    · intro n x
      simp only [Sheet.shift,e,h.1,circle_add,t]
    rw [map_add,map_smul]
    filter_upwards [b,h.2.1 k P,Lp.coeFn_add (whiteMap canonical u) (r • whiteMap canonical t),
      Lp.coeFn_smul r (whiteMap canonical t)] with x f g l i
    rw [l,Pi.add_apply,i,Pi.smul_apply]
    exact congrArg₂ (·+·) f (congrArg (r*·) g)

end Space
end UV.PhotonLimit

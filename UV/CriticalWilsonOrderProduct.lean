import UV.CriticalWilsonOrder

/-! Preservation under multiplication by a charge-dependent scalar. This gives both orders of differentiation for the quotient without a formal power series assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
variable {L:List (I→ℝ)} {f g p q:(I→ℝ)→ℝ→ℂ} {n:ℕ}

theorem charge_scalar {w:ℝ→ℂ} {f:ℝ→ℂ} (u:ContDiff ℝ ↑(n+1) f) (d:ContDiff ℝ ↑(n+1) w):
    deriv (f*w)=deriv f*w+f*deriv w:=by
  funext e
  exact deriv_mul (by simpa only [iteratedDeriv_zero] using (contDiff_nat_iff_iteratedDeriv.mp u).2 0 (Nat.succ_pos _) e)
    (by simpa only [iteratedDeriv_zero] using (contDiff_nat_iff_iteratedDeriv.mp d).2 0 (Nat.succ_pos _) e)

theorem mixed_product (w:ℝ→ℂ) (d:ContDiff ℝ n w)
    (u:∀ x,ContDiff ℝ n (f x)) (v:∀ x,ContDiff ℝ n (g x))
    (m:∀ k≤n,MixedOrder L f g k):
    MixedOrder L (fun x=>f x*w) (fun x=>g x*w) n:=by
  induction n generalizing w f g with
  | zero=>
    have a:=m 0 le_rfl
    constructor
    · intro e;exact (a.smooth e).mul contDiff_const
    · intro e
      simp only [iteratedDeriv_zero,Pi.mul_apply]
      simpa only [iteratedDeriv_zero] using
        (mixed_const L _ (a.smooth e) (w e)).trans (congrArg (fun h:E→ℂ=>fun x=>h x*w e) (a.order e))
    · exact a.joint.mul (d.continuous.comp continuous_snd)
  | succ n ih=>
    have l: (n:WithTop ℕ∞)≤↑(n+1):=by simp
    have dw:ContDiff ℝ n (deriv w):=d.deriv'
    have uf (x:E):ContDiff ℝ n (deriv (f x)):=(u x).deriv'
    have vg (x:E):ContDiff ℝ n (deriv (g x)):=(v x).deriv'
    have b (k:ℕ) (t:k≤n):MixedOrder L (fun x=>deriv (f x)) (fun x=>deriv (g x)) k:=by
      have h:=m (k+1) (Nat.succ_le_succ t)
      constructor
      · intro e;simpa only [iteratedDeriv_succ'] using h.smooth e
      · intro e;simpa only [iteratedDeriv_succ'] using h.order e
      · simpa only [iteratedDeriv_succ'] using h.joint
    have h₁:=ih w (d.of_le l) uf vg b
    have h₂:=ih (deriv w) dw (fun x=>(u x).of_le l) (fun x=>(v x).of_le l)
      (fun k t=>m _ (t.trans (Nat.le_succ _)))
    have a:=h₁.add h₂ (fun x=>(uf x).mul (d.of_le l)) (fun x=>(vg x).mul (d.of_le l))
      (fun x=>((u x).of_le l).mul dw) (fun x=>((v x).of_le l).mul dw)
    constructor
    · intro e
      simp only [iteratedDeriv_succ',fun x=>charge_scalar (u x) d]
      exact a.smooth e
    · intro e
      simp only [iteratedDeriv_succ',fun x=>charge_scalar (u x) d,fun x=>charge_scalar (v x) d]
      exact a.order e
    · simp only [iteratedDeriv_succ',fun x=>charge_scalar (v x) d]
      exact a.joint


end UV.CriticalWilson

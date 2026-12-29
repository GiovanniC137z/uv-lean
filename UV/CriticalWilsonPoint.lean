import UV.CriticalWilsonMarks
import UV.CriticalWilsonControl
import UV.CriticalWilsonInverse
import UV.ZeroMinorRate

/-! Common data for a real Wilson sample. The bound on the field may depend on the depth and on the sample, independently of the charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
open UV.ChargeGrowth
variable {D:ChordFrame} {m:ℝ} (hm:0<m)

structure Point (D:ChordFrame) where
  σ:ℝ
  hs:0<σ
  h1:σ≤1
  F:UV.BoundedHop.Field
  ha:ContDiff ℝ ∞ F.A
  hp:LatticePeriodic D.basis F.A
  M:ℝ
  hm:1≤M
  cost:∀ x,‖F.A x‖≤M

namespace Point
variable (p:Point D)
def scale := p.M/p.σ^2
theorem scale_one : 1≤p.scale:=by
  have:=p.hs
  rw [scale,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ this.le p.h1).trans p.hm

def A (e:ℝ):=fullHop D.basis p.hs e p.F.ha
def R (e:ℝ):=massiveInverse hm (full_skew p.hs e p.F.ha p.hp)
def vacuum (m:ℝ) (e:ℝ):ℂ:=scalarDet D p.hs p.F m e
def opened {l:ℕ} (v w:Fin l→SpinSpace D.basis) (e:ℝ):=openMinor p.hs hm e p.F.ha p.hp v w

theorem a_price (D:ChordFrame) (n:ℕ) (hn:0<n):
    Price scale (fun _=>1) (fun _=>univ) (A (D:=D)) n:=by
  obtain ⟨C,hC,H⟩:=price_all D 1
  refine ⟨C n,hC _,fun p e _=>?_⟩
  have a:=p.hs
  have b:=zero_lt_one.trans_le p.hm
  have k:=(H p.hs p.h1 p.F b.le p.cost n e).1
  change ‖iteratedDeriv n (fun t=>fullHop D.basis p.hs t p.F.ha) e‖≤_
  rw [(hopping_smooth D.basis p.hs p.F).2,mul_one]
  apply k.trans
  have v:(p.σ^3)^n≤p.σ^3:=by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity:0≤p.σ^3) (pow_le_one₀ a.le p.h1) (show 1≤n from hn)
  have ht:=hC n
  unfold scale
  rw [div_pow,mul_pow]
  field_simp
  convert mul_le_mul_of_nonneg_left v ht using 1
  ring

theorem r_smooth : ContDiff ℝ ∞ (p.R hm):=by
  let b:=fun _:Unit=>p.F
  let h:=fun _:Unit=>p.hp
  change ContDiff ℝ ∞ (resolvent D.basis p.hs hm b h ())
  rw [resolvent_ring]
  apply contDiff_iff_contDiffAt.mpr
  intro e
  let u:=massUnit D.basis p.hs hm b h () e
  exact (contDiffAt_ringInverse ℝ u).comp e
    ((contDiffAt_const (c:=(m:ℂ) • ContinuousLinearMap.id ℂ (SpinSpace D.basis))).add
      (hopping_smooth D.basis p.hs p.F).1.contDiffAt)

theorem r_control (D:ChordFrame) : Control scale (fun p:Point D=>p.R hm):=by
  have ha (p:Point D):ContDiff ℝ ∞ p.A:=(hopping_smooth ..).1
  have hd (p:Point D) (e:ℝ) : HasDerivAt (p.R hm) (-(p.R hm e * deriv p.A e * p.R hm e)) e:=by
    have hv:deriv p.A=jetOp D.basis p.hs p.F 1:=by
      simpa only [iteratedDeriv_one] using (hopping_smooth D.basis p.hs p.F).2 1
    rw [hv]
    exact resolvent_derivative D.basis p.hs hm (fun _:Unit=>p.F) (fun _=>p.hp) () e
  have hr (p:Point D):ContDiff ℝ ∞ (p.R hm):=p.r_smooth hm
  exact ⟨hr,inverse_scale hr ha hd
    ⟨m⁻¹,by positivity,fun p e=>inverse_bound hm (full_skew p.hs e p.F.ha p.hp)⟩
    (a_price D)⟩

theorem minor_control {l:ℕ} (v w:Fin l→SpinSpace D.basis):
    Control scale (fun p:Point D=>p.opened hm v w):=by
  unfold opened openMinor
  apply control_det
  intro i j
  let L:=((innerSL ℂ (v i)).comp
    (ContinuousLinearMap.apply ℂ (SpinSpace D.basis) (w j))).restrictScalars ℝ
  exact (r_control hm D).linear L

end Point


end UV.CriticalWilson

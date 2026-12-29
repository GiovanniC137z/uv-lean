import UV.CriticalWilsonWindow

/-! Mixed minors and the physical determinant are controlled at the same sample. Low orders preserve the endpoint power, and every order retains the full window gain. -/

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
namespace Point
variable {l:ℕ} (v w:Fin l→SpinSpace D.basis)

def source (p:Point D) (e:ℝ):ℂ:=p.vacuum m e * p.opened hm v w e

theorem source_smooth (p:Point D):ContDiff ℝ ∞ (source hm v w p):=
  (p.vacuum_smooth (m:=m)).mul ((minor_control hm v w).smooth p)

theorem source_twice (n:ℕ) (hn:n≤2):
    ∃ C:ℝ,0≤C ∧ ∀ p:Point D,∀ e,
      ‖iteratedDeriv n (source hm v w p) e‖≤ C*p.bare m*p.scale^n:=by
  have h:=price_mul (n:=n) (fun p:Point D=>p.vacuum_smooth) (minor_control hm v w).smooth
    (fun k hk=>vacuum_twice hm D k (by omega)) (fun k _=>(minor_control hm v w).bound k)
  simpa [Price,source] using h

abbrev WindowPoint (D:ChordFrame) (m:ℝ) := {z:Point D × ℝ × ℝ // z.1.Room m z.2.1 z.2.2}

def reach (n:ℕ):ℕ:=(n+4)*n

theorem source_high (n:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:Point D) e q, p.Room m e q →
      ‖iteratedDeriv n (source hm v w p) e‖ ≤ C*(p.bare m*exp (-q))*p.scale^(reach n):=by
  let T:=fun z:WindowPoint D m=>z.val.1
  let s:=fun z:WindowPoint D m=>(T z).scale^(n+4)
  let U:=fun z:WindowPoint D m=>({z.val.2.1}:Set ℝ)
  let P:=fun z:WindowPoint D m=>(T z).bare m *exp (-z.val.2.2)
  have a (k:ℕ) (hk:k≤n):Price s P U (fun z=>(T z).vacuum m) k:=by
    obtain ⟨C,hC,H⟩:=vacuum_high hm D k
    refine ⟨C,hC,fun z e he=>?_⟩
    change e=z.val.2.1 at he
    subst e
    apply (H _ _ _ z.property).trans
    have p:= (T z).scale_one
    have u:0≤C*P z:=by unfold P bare;positivity
    apply mul_le_mul_of_nonneg_left _ u
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans p) _)
      (pow_le_pow_right₀ p (by omega)) _
  have b (k:ℕ) (_:k≤n):Price s (fun _=>1) U (fun z=>(T z).opened hm v w) k:=by
    obtain ⟨C,hC,H⟩:=(minor_control hm v w).read k
    refine ⟨C,hC,fun z e _=>?_⟩
    rw [mul_one]
    apply (H (T z) e).trans
    apply mul_le_mul_of_nonneg_left _ hC
    have p:=(T z).scale_one
    apply pow_le_pow_left₀ (zero_le_one.trans p)
    exact le_self_pow₀ p (by omega)
  obtain ⟨C,hC,c⟩:=price_mul (fun z=>(T z).vacuum_smooth)
    (fun z=>(minor_control hm v w).smooth (T z)) a b
  refine ⟨C,hC,fun p e q hp=>?_⟩
  simpa only [T,s,P,mul_one,source,reach,pow_mul] using
    c (⟨(p,e,q),hp⟩:WindowPoint D m) e rfl

end Point


end UV.CriticalWilson

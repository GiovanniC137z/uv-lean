import UV.CriticalWilsonPoint

/-! Uniform scaled bounds for the first two derivatives of the physical vacuum. All constants are independent of the point in the ensemble. -/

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

def lead (m:ℝ) (p:Point D):=mainScale D m*(p.σ^6)⁻¹
def bare (m:ℝ) (p:Point D):=exp (p.lead m / 2)

theorem vacuum_smooth (p:Point D) : ContDiff ℝ ∞ (p.vacuum m):=
  scalarDet_smooth D p.hs p.F m p.ha p.hp

theorem constants (D:ChordFrame) (m:ℝ):
    ∃ C:ℕ→ℝ, (∀ n,0≤C n) ∧ ∀ (p:Point D) n e,
      ‖iteratedDeriv n (hop D p.hs p.F m 0) e‖ ≤ C n*(p.σ*p.M)^n/p.σ^3:=by
  obtain ⟨C,hC,H⟩:=price_all D m
  refine ⟨C,hC,fun p n e=>?_⟩
  rw [hop,(table_smooth ..).2]
  exact (H p.hs p.h1 p.F (zero_le_one.trans p.hm) p.cost n e).2

theorem small_circle (D:ChordFrame) (m:ℝ):
    ∃ T:ℝ,0<T ∧ ∀ p:Point D, ∀ H:ℝ, (∀ e,‖(hop D p.hs p.F m 0 e).2‖^2 ≤ H) →
      ∀ n:ℕ,n≤2 → ∀ e, ‖iteratedDeriv n (p.vacuum m) e‖≤
        (n.factorial:ℝ)*(T*p.scale)^n*exp ((H+7)/2):=by
  obtain ⟨C,hC,h⟩:=constants D m
  let T:=1+C 1+√((2+C 0)*C 2)
  have t:0<T:=by unfold T; have:=hC 1; positivity
  refine ⟨T,t,?_⟩
  intro p H hH n hn e
  have a:=p.hs
  have b:=zero_lt_one.trans_le p.hm
  have h0:=hC 0
  have h1:=hC 1
  have h2:=hC 2
  have f:Envelope (hop D p.hs p.F m 0) H (C 0/p.σ^3) (C 1*p.scale)
      (C 2*p.M^2 / p.σ):=by
    refine ⟨chiral D p.hs p.F m p.hp,fun y=>?_,hH,fun y=>?_,fun y=>?_⟩
    · apply (norm_snd_le _).trans
      simpa using h p 0 y
    · rw [←iteratedDeriv_one]
      exact (h p 1 y).trans_eq (by unfold scale;field_simp)
    · exact (h p 2 y).trans_eq (by field_simp)
  rw [show p.vacuum m = _ from actual D p.hs p.F m p.ha p.hp]
  apply f.twice e n hn (mul_pos t (zero_lt_one.trans_le p.scale_one))
  · apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans p.scale_one)
    dsimp [T];linarith [sqrt_nonneg ((2+C 0)*C 2)]
  have u:(2+C 0)*C 2≤T^2:=(sq_sqrt (by positivity:0≤(2+C 0)*C 2)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (by unfold T;linarith) 2)
  have g:=(mul_le_mul_of_nonneg_right
    (show 2*p.σ^3+C 0≤2+C 0 by linarith [pow_le_one₀ a.le p.h1 (n:=3)]) h2).trans u
  unfold scale
  field_simp
  linarith only [g]

include hm in
theorem vacuum_twice (D:ChordFrame) (n:ℕ) (hn:n≤2):
    Price scale (bare m) (fun _=>univ) (fun p:Point D=>p.vacuum m) n:=by
  obtain ⟨T,t,f⟩:=small_circle D m
  obtain ⟨K,_,H⟩:=square_price D m hm
  refine ⟨(n.factorial:ℝ)*T^n*exp ((K+7)/2),by positivity,fun p e _=>?_⟩
  have h (y:ℝ):‖(hop D p.hs p.F m 0 y).2‖^2≤p.lead m+K:=by
    exact sub_le_iff_le_add'.mp ((abs_le.mp (H p.hs p.h1 p.F y)).2)
  apply (f p _ h _ hn e).trans_eq
  rw [bare,show (p.lead m+K+7)/2=p.lead m/2+(K+7)/2 by ring,exp_add,mul_pow]
  ring
end Point


end UV.CriticalWilson

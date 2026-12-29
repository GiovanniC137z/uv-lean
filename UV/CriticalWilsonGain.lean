import UV.CriticalWilsonDeficit

/-! Polynomial savings of arbitrary order, directly in terms of σ⁶ + σ¹²S⁴. This avoids any measurable selection of a favorable Fourier projection. -/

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

include hm in
theorem buy (D:ChordFrame) (A:ℝ):
    ∃ c:ℝ,0<c ∧ ∀ (p:Point D) (e S:ℝ), 1≤S → ShiftCost p e m (A*S/p.σ^3) →
      p.Room m e (c/spend p.σ S-1):=by
  let T:=mainScale D m
  have t:0<T:=scale_pos D m hm
  obtain ⟨K,hK,H⟩:=square_price D m hm
  have kp:=zero_lt_one.trans_le hK
  obtain ⟨B,hB,hb⟩:=radius (A:=A) t
  have bp:=zero_lt_one.trans_le hB
  let U:=rankPrice D*B^4
  have u:0≤U:=mul_nonneg (rank_one D).le (by positivity)
  let C:=(T/2)^2/(64*U+64*T+64*K+32+2*(2+K)^2)
  refine ⟨C/2,by unfold C;positivity,?_⟩
  intro p e S hS h a ha
  have sp:=zero_lt_one.trans_le hS
  have d:=p.hs
  let F:=(hop D p.hs p.F m 0 e).2
  obtain ⟨s,hs,w⟩:=rank D (one_le_mul_of_one_le_of_one_le hB hS)
  have l:=tail p e h (mul_pos bp sp) _ w
  have j: 4*(A*S/p.σ^3)^2/(B*S)^2 ≤ (T/2)*(p.σ^6)⁻¹:=by
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity:0≤(p.σ^6)⁻¹))
    field_simp
    linarith
  obtain ⟨l1,u1⟩:=abs_le.mp (H p.hs p.h1 p.F e)
  have x:(T/2)*(p.σ^6)⁻¹ ≤ low F s+K:=by
    dsimp only [F,T] at *
    linarith only [l1,l,j]
  have r:(s.card:ℝ)+‖F‖^2≤U*S^4+T*(p.σ^6)⁻¹+K:=by
    dsimp only [U,F,T]
    rw [mul_pow] at hs
    linarith only [hs,u1]
  have g:=budget F a s ha (by positivity) x (le_refl _)
  have y:C≤spend p.σ S*(1+loss a):=pay t u hK d p.h1 (loss_nn a) r g
  have z:0<spend p.σ S:=by unfold spend;positivity
  have J:C/spend p.σ S≤1+loss a:=(div_le_iff₀ z).mpr (by rwa [mul_comm])
  rw [div_right_comm C 2]
  linarith only [J]

include hm in
theorem save (D:ChordFrame) (A:ℝ) (N:ℕ):
    ∃ B:ℝ,0≤B ∧ ∀ (p:Point D) (e S:ℝ), 1≤S → ShiftCost p e m (A*S/p.σ^3) →
      ∃ q:ℝ,p.Room m e q ∧ exp (-q)≤B*(spend p.σ S)^N:=by
  obtain ⟨c,hc,H⟩:=buy hm D A
  refine ⟨exp 1 * N.factorial / c^N,by positivity,?_⟩
  intro p e S hS u
  let t:=spend p.σ S
  have ht:0<t:=by have:=p.hs;unfold t spend;positivity
  refine ⟨_,H p e S hS u,?_⟩
  have f:=Real.pow_div_factorial_le_exp (c/t) (by positivity) N
  change exp (-(c/t-1))≤exp 1*N.factorial/c^N*t^N
  rw [neg_sub,exp_sub,div_le_iff₀ (by positivity)]
  rw [div_pow] at f
  field_simp at f ⊢
  linarith


end UV.CriticalWilson

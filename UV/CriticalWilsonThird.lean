import UV.CriticalWilsonOrigin

/-! Strict Peano order, including equality at α=6/7, and the third ordinary derivative above 6/11. The latter uses a separate expansion of the actual second derivative. -/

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)
open scoped Asymptotics
variable (a:B.Admitted G)

def Allows (N:ℕ):Prop:=6/7≤B.α ∨ (N:ℝ)<4*(G.d+1)/(6-7*B.α)

theorem choose_split {N:ℕ} (p:B.Allows G N):
    ∃ ρ:ℝ,0<ρ ∧ 0<7*B.α-6+4*ρ ∧ (N:ℝ)<(G.d+1)/ρ:=by
  have d:=G.hd
  by_cases g:6/7≤B.α
  · have l:0<(G.d+1)/((N:ℝ)+1):=div_pos (by linarith) (by positivity)
    refine ⟨_,l,by linarith,?_⟩
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by linarith:G.d+1≠0)]
    linarith
  have l:=p.resolve_left g
  have z:=lt_of_not_ge g
  have l':(N:ℝ)*(6-7*B.α)<4*(G.d+1):=(lt_div_iff₀ (by linarith)).mp l
  let w:=(6-7*B.α)/4
  have b:0<w:=by unfold w;linarith
  have u:(N:ℝ)*w<G.d+1:=by unfold w;linarith
  by_cases e:N=0
  · subst N
    exact ⟨w+1,by positivity,by unfold w;linarith,by
      rw [Nat.cast_zero];exact div_pos (by linarith) (by positivity)⟩
  have n:0<(N:ℝ):=by positivity
  obtain ⟨ρ,r,m⟩:=exists_between ((lt_div_iff₀' n).mpr u)
  have q:=b.trans r
  exact ⟨ρ,q,by unfold w at r;linarith,(lt_div_iff₀ q).mpr ((lt_div_iff₀' n).mp m)⟩

include h a
theorem expansion (N:ℕ) (p:B.Allows G N):
    ExpansionAt (B.value v w G J) (B.jet v w G J) N:=by
  obtain ⟨ρ,r,q,l⟩:=B.choose_split G p
  exact (B.origin_quantitative v w G h a r q N).expansion l

theorem third (b:6/11<B.α):
    HasDerivAt (iteratedDeriv 2 (B.value v w G J)) (B.native v w G J 3 0) 0:=by
  obtain ⟨ρ,u,z⟩:=(matched_charge_second_split _).mpr b
  obtain ⟨p,l⟩:=max_lt_iff.mp u
  obtain ⟨y,c,d⟩:=exists_between (show ρ-1<B.α-1 by linarith)
  have m:=B.split_order v w G h a p (by linarith)
    (B.critical_two v w G a d 2 le_rfl) (by linarith) 1
  have q:=m.expansion (by rw [Nat.cast_one,lt_div_iff₀ p];linarith)
  rw [((B.twice v w G h a).2 2 le_rfl).1,hasDerivAt_iff_isLittleO_nhds_zero]
  unfold ExpansionAt at q
  have x:B.native v w G J (0+2) 0=B.derivative v w G J 2 0:=
    (B.origin_absolute v w G h a 2).2.2.symm
  simp only [poly,Finset.sum_range_succ,Finset.sum_range_zero,x,zero_add,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_zero,pow_one,←sub_sub] at q
  apply Asymptotics.IsLittleO.of_norm_right
  simpa only [Real.norm_eq_abs,zero_add] using q

end Chords
end UV.CriticalWilson

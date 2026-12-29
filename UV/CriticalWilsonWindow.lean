import UV.CriticalWilsonBounded

/-! The determinant and all tested open sources on arbitrary charge windows. A common lower bound on the column deficit suffices at every derivative order. -/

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

def Room (m:ℝ) (p:Point D) (e q:ℝ) : Prop:=
  ∀ a:HSKernel Ix, ‖(hop D p.hs p.F m 0 e).2-a‖≤1→ 2*q≤loss a

theorem no_gain (p:Point D) (e:ℝ):p.Room m e 0:=by
  intro a _
  have u:=compress a ∅
  simpa [low] using u

theorem scale_cost (p:Point D) (j:ℕ):
    (p.σ*p.M)^j / p.σ^3 ≤ p.scale^(j+2):=by
  have a:=p.hs
  have b:=zero_lt_one.trans_le p.hm
  have u:p.σ*p.M≤p.scale:=by
    unfold scale
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right (pow_le_one₀ a.le p.h1 (n:=3)) b.le using 1 <;> ring
  have v:1/p.σ^3≤p.scale^2:=by
    unfold scale
    field_simp
    exact p.h1.trans (one_le_pow₀ p.hm)
  rw [pow_add,div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) u _) v (by positivity)
    (pow_nonneg (zero_le_one.trans p.scale_one) _)

theorem circle_cost (p:Point D) (C:ℕ→ℝ) (hC:∀ k,0≤C k) (n:ℕ) :
    (1+C 0*p.scale^2)*markScale (fun j=>C j*p.scale^(j+2)) n ≤
      (1+C 0)*markScale C n * (p.scale^(n+4)):=by
  have s:=p.scale_one
  have a:=zero_lt_one.trans_le s
  have u:1+C 0*p.scale^2≤(1+C 0)*p.scale^2:=by
    rw [add_mul,one_mul];exact add_le_add (one_le_pow₀ s) le_rfl
  have v:markScale (fun j=>C j*p.scale^(j+2)) n≤markScale C n*p.scale^(n+2):=by
    rw [markScale,markScale,add_mul,one_mul,Finset.sum_mul]
    apply add_le_add (one_le_pow₀ s)
    exact Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ s (by have:=Finset.mem_range.mp hi;omega)) (hC _)
  have y:0≤markScale (fun j=>C j*p.scale^(j+2)) n:=add_nonneg zero_le_one
    (Finset.sum_nonneg (fun i _=>mul_nonneg (hC _) (by positivity)))
  have:=hC 0
  exact (mul_le_mul u v y (by positivity)).trans_eq (by ring)

include hm in
theorem vacuum_high (D:ChordFrame) (n:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:Point D) e q, p.Room m e q →
      ‖iteratedDeriv n (p.vacuum m) e‖ ≤
        C*(p.bare m*exp (-q))*(p.scale^(n+4))^n:=by
  obtain ⟨C,hC,h⟩:=constants D m
  obtain ⟨K,_,H⟩:=square_price D m hm
  have z:0≤markScale C n:=add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _=>hC _))
  have c:=hC 0
  refine ⟨(n.factorial:ℝ)*((1+C 0)*markScale C n)^n*exp ((K+3)/2), by positivity,?_⟩
  intro p e q hq
  have g (j:ℕ): ‖iteratedDeriv j (hop D p.hs p.F m 0) e‖ ≤ C j*p.scale^(j+2):=by
    exact (h p j e).trans ((mul_div_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (p.scale_cost j) (hC _)))
  have l:‖(hop D p.hs p.F m 0 e).2‖≤C 0*p.scale^2:=
    (norm_snd_le _).trans (by simpa using g 0)
  have b:‖(hop D p.hs p.F m 0 e).2‖^2≤p.lead m+K:=
    sub_le_iff_le_add'.mp ((abs_le.mp (H p.hs p.h1 p.F e)).2)
  rw [show p.vacuum m = _ from actual D p.hs p.F m p.ha p.hp]
  apply ((chiral D p.hs p.F m p.hp).derivative e n g l b (2*q) (fun a u _=>hq a u)).trans
  have w:0≤markScale (fun j=>C j*p.scale^(j+2)) n:=add_nonneg zero_le_one
    (Finset.sum_nonneg (fun i _=>mul_nonneg (hC _) (pow_nonneg (zero_le_one.trans p.scale_one) _)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (circle_cost p C hC n) n)
    (by positivity:0≤(n.factorial:ℝ))) (exp_pos _).le).trans_eq (by
      rw [bare,show (p.lead m+K+3-2*q)/2=p.lead m/2+((K+3)/2+ -q) by ring,exp_add,
        exp_add,mul_pow];ring)
end Point


end UV.CriticalWilson

import UV.OpticalAngularVacuumGrading
import UV.RelativisticFlightVacuumGenerator

/-! The exact angular square is recovered on each occupation. The uniform relative estimate gives the shifted graph, its self-adjoint Hamiltonian, the transfer generator and a reducing neutral subspace. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (δ θ:ℝ) (l j:ℤ)

theorem unit_weight (x:Occupied n):
    ‖embed _ x‖^2=∑ a∈x.support,‖x a‖^2:=by
  have t:weighted (fun _:fibres n=>1) x=embed _ x:=by
    ext i
    simp only [weighted_at,embed_at,Complex.ofReal_one,one_mul]
  have k:=level_diag (fun _:fibres n=>1) x
  simp only [level,t,one_mul] at k
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact k

theorem angular_exact (r:ℝ) (x:Occupied n):
    (floorBlock M e δ n r x x).re+(remainder δ θ l j n r x x).re=
      (diagonalBlock M quartic 0 e n r x x).re+
      ∑ a∈x.support,frequency θ l j a.1^2/r^8*‖x a‖^2:=by
  rw [floorBlock,Complex.add_re,Complex.re_ofReal_mul,remainder,Complex.re_ofReal_mul,level_diag,
    add_assoc]
  refine congrArg (_+·) ?_
  have t:⟪embed _ x,embed _ x⟫.re=∑ a∈x.support,‖x a‖^2:=
    (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm.trans (unit_weight x)
  rw [t,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  unfold excess
  ring

variable (a:allowed M δ) (b:Separated δ θ l j)

def blockForm (x y:C (Occupied n)):ℂ:=
  anchored M e h δ a x y+quartic.potential (remainder δ θ l j n) x y

include b in
theorem block_trial:Trial (Decay.entrance quartic n) (blockForm M e h δ θ l j a):=
  (remainder_admissible δ θ l j b n).extend (anchored_trial M e h δ a)

def operatorBlock:Closed (Decay.entrance quartic n) (blockForm M e h δ θ l j a):=
  (block_trial M e h δ θ l j a b).close

theorem conserve_charge:
    Lowest.Preserves (Lowest.zeroCharge n) (blockForm M e h δ θ l j a):=by
  intro x y
  have p:⟪Decay.entrance quartic n (Lowest.zeroCharge n x),Decay.entrance quartic n y⟫=
      ⟪Decay.entrance quartic n x,Decay.entrance quartic n (Lowest.zeroCharge n y)⟫:=
    Lowest.projected_inner quartic (Lowest.sector Lowest.neutral) x y
  rw [blockForm,blockForm,anchored,shifted,shifted,floor_neutral M e δ n x y,
    hop_neutral M e h x y,p,add_right_inj]
  unfold Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,Lowest.zeroCharge,Lowest.keep_at,remainder,level,lp.inner_eq_tsum]
  refine congrArg (_*·) (congrArg (_*·) (tsum_congr fun i=>?_))
  simp only [embed_at,weighted_at,Lowest.cut_at]
  split <;>simp

theorem physical_block:
    let c:=operatorBlock M e h δ θ l j a b
    let B:=shift M e h δ a
    c.Hamiltonian B ∧
    (∀ x y:Block n,c.graph B x y ↔ HasDerivWithinAt (fun t=>evolve c B t x) (-y) (Ici 0) 0) ∧
    ∃ P:Block n→L[ℂ]Block n, IsSelfAdjoint P ∧ IsIdempotentElem P ∧
      (∀ x,P (Decay.entrance quartic n x)=Decay.entrance quartic n (Lowest.zeroCharge n x)) ∧
      (∀ t,Commute (evolve c B t) P):=by
  intro c B
  have t:=block_trial M e h δ θ l j a b
  obtain ⟨P,v,i,k,r⟩:=preserving_transfer c (Lowest.zeroCharge n)
    (Lowest.keep_twice (Lowest.sector Lowest.neutral))
    (Lowest.projected_inner quartic (Lowest.sector Lowest.neutral)) (conserve_charge M e h δ θ l j a)
  exact ⟨c.hamiltonian B t,generator_iff c B t,P,v,i,k,r B⟩

end UV.WilsonForm.AngularVacuum

import UV.OpticalEndpointGapEnvelope

/-! Chaining on closed dyadic cells, including both slab endpoints. One random constant controls all times simultaneously. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

variable {T:ℝ} {p:RadialHistory T}

def chain (p:RadialHistory T) := rough p/(1-shrink)
theorem chain_nn (p:RadialHistory T) : 0≤chain p :=
  div_nonneg (rough_nn _) (sub_nonneg.mpr shrink_lt.le)

theorem chain_step (p:RadialHistory T) (n:ℕ) :
    chain p*shrink^(n+1)+rough p*shrink^(n+1)≤chain p*shrink^n := by
  have e:=mul_le_of_le_one_right (rough_nn p) shrink_lt.le
  have h:chain p*(1-shrink)=rough p := div_mul_cancel₀ _ (sub_pos.mpr shrink_lt).ne'
  rw [pow_succ]
  calc
    _ = (chain p*shrink+rough p*shrink)*shrink^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg shrink_pos.le _)

theorem near_grid (hp:envelope p≠⊤) {t:ℝ} (d:ℕ) {n k:ℕ} (hk:k<2^n)
    (a:t∈Icc (grid T n k) (grid T n (k+1))) :
    ∃ y:ℝ, |y-t|≤step T (n+d) ∧ |p.val y-p.val (grid T n k)|≤chain p*shrink^n := by
  induction d generalizing n k with
  | zero =>
    refine ⟨grid T n k,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr a.1),Nat.add_zero,←grid_length T n k]
      linarith [a.2]
    · rw [sub_self,abs_zero]
      exact mul_nonneg (chain_nn p) (pow_nonneg shrink_pos.le _)
  | succ d ih =>
    rw [show n+(d+1)=n+1+d by omega]
    have w := chain_step p n
    have h : 0≤rough p*shrink^(n+1) := mul_nonneg (rough_nn p) (pow_nonneg shrink_pos.le _)
    have l:2*k+1<2^(n+1):=by rw [pow_succ];omega
    by_cases z:t≤grid T (n+1) (2*k+1)
    · obtain ⟨y,u,v⟩:=ih (n:=n+1) (k:=2*k) (by omega) ⟨by rw [grid_even];exact a.1,z⟩
      rw [grid_even] at v
      exact ⟨y,u,v.trans ((le_add_of_nonneg_right h).trans w)⟩
    · obtain ⟨y,u,v⟩:=ih l ⟨(not_le.mp z).le,
       by rw [show 2*k+1+1=2*(k+1) by omega,grid_even];exact a.2⟩
      have r:=rough_controls hp (n:=n+1) (k:=2*k) (by omega)
      rw [grid_even] at r
      exact ⟨y,u,(abs_sub_le _ _ _).trans ((add_le_add v r).trans w)⟩

theorem cell_modulus (hp:envelope p≠⊤) {t:ℝ} {n k:ℕ} (hk:k<2^n)
    (a:t∈Icc (grid T n k) (grid T n (k+1))) :
    |p.val t-p.val (grid T n k)|≤chain p*shrink^n := by
  choose y u v using fun d=>near_grid hp d hk a
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt
  have g : Tendsto (fun d=>step T (n+d)) atTop (𝓝 0) := by
    simpa [step,pow_add] using (((e.const_mul (shrink^n)).pow 3).const_mul T)
  have s : Tendsto y atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [g.eventually (gt_mem_nhds hε)] with d hd
    rw [Real.dist_eq]
    exact (u d).trans_lt hd
  exact le_of_tendsto (((p.val.continuous.continuousAt.tendsto.comp s).sub_const _).abs)
    (.of_forall v)

end Gap

end UV.OpticalMoment

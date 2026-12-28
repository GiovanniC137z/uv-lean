import UV.OpticalEndpointOrderedAnchor
import UV.OpticalEndpointOrderedFredholm

/-! Summing alternating lengths, with a volume factor for the unintegrated anchor and a geometric cost per pair of extra steps. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder
variable (p:M.Path) (hp:M.inside p) (A:Flux) (e:ℝ)

include hp in
theorem word_i (n:ℕ) : Integrable (M.orderedWord p A e n) (M.polygonLaw n) := by
  let K:=M.slabHop p A e hp
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
    (∏ i:Idx n,(K (decide (i.val%2=0))).bound) (ae_of_all _ fun v=>?_ )
  · exact Finset.measurable_prod _ fun i _=>M.edge_m (p:=fun _=>p)
      measurable_const (constant_flux A) measurable_const (decide (i.val%2=0))
        (measurable_pi_apply i) (measurable_pi_apply (i+1))
  · rw [orderedWord,norm_prod]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>(K _).bounded ..)

theorem log_series (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,
      Summable (fun n=>∫ v,‖M.orderedWord p A e n v‖ ∂M.polygonLaw n) ∧
      Summable (fun n=>M.orderedCycle p A e n/((n:ℂ)+1)) ∧
      ‖M.orderedLog p A e‖≤C*M.B p := by
  obtain ⟨c,a,b⟩:=M.ordered_abs
  have z:=M.contraction_nn
  have l:=M.contraction_lt small
  have u:=summable_geometric_of_lt_one (sq_nonneg M.contraction)
    (by rw [sq];exact mul_lt_one_of_nonneg_of_lt_one_left z l l.le)
  refine ⟨c*(∑' n:ℕ,(M.contraction^2)^n),mul_nonneg a (tsum_nonneg fun _=>by positivity),
    fun p h A e=>?_⟩
  have d:=u.mul_left (c*M.B p)
  have r (n:ℕ) : 0≤∫ v,‖M.orderedWord p A e n v‖ ∂M.polygonLaw n :=
    integral_nonneg fun _=>norm_nonneg _
  have j:=d.of_nonneg_of_le r (b p h A e)
  have f (n:ℕ) : ‖M.orderedCycle p A e n/((n:ℂ)+1)‖≤
      ∫ v,‖M.orderedWord p A e n v‖ ∂M.polygonLaw n := by
    rw [norm_div,show (n:ℂ)+1=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (norm_nonneg _) (by simp)).trans (norm_integral_le_integral_norm _)
  have g:=j.of_norm_bounded f
  refine ⟨j,g,?_⟩
  rw [orderedLog,norm_neg]
  refine (norm_tsum_le_tsum_norm g.norm).trans
    ((g.norm.tsum_le_tsum f j).trans ((j.tsum_le_tsum (b p h A e) d).trans_eq ?_))
  rw [tsum_mul_left]
  ring

theorem det_envelope (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,
      0<M.orderedDet p A e ∧ M.orderedDet p A e≤exp (C*M.B p) := by
  obtain ⟨C,c,b⟩:=M.log_series small
  exact ⟨C,c,fun p h A e=>⟨exp_pos _,exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (b p h A e).2.2)⟩⟩

end Model

end UV.OpticalMoment

import UV.OpticalEndpointBundleDeep

/-! A finite dyadic envelope simultaneously pays every transverse end along a surviving optical trajectory, with one constant per occupied scale. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping Hopping.Window Gap Magnetic

def leaf (j:ℕ) := M.a/(2:ℝ)^j
theorem leaf_pos (j:ℕ) : 0<M.leaf j :=div_pos M.ha (by positivity)
theorem leaf_le (j:ℕ) : M.leaf j≤M.a :=
  div_le_self M.ha.le (one_le_pow₀ (by norm_num))

theorem scales {r:ℝ} (h:r≤M.a) {n:ℕ} (s:M.leaf n≤r) :
    ∃ j∈Finset.range (n+1),M.leaf j≤r ∧ r≤2*M.leaf j := by
  induction n with
  | zero=>
    exact ⟨0,by simp,s,by simp only [leaf,pow_zero,div_one];linarith [M.ha]⟩
  | succ n ih=>
    by_cases k:M.leaf n≤r
    · obtain ⟨j,a,b⟩:=ih k
      exact ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp a).trans (Nat.lt_succ_self _)),b⟩
    · exact ⟨n+1,by simp,s,(le_of_not_ge k).trans_eq (by unfold leaf;rw [pow_succ];field_simp)⟩

def transverseCell (j:ℕ) (z:Photon) :=
  ENNReal.ofReal ((2*M.leaf j/M.a)^2) * ENNReal.ofReal
    (orderedTorusTransverse M.δ (M.leaf j) z.1 z.2)

theorem transverseCell_m (j:ℕ) : Measurable (M.transverseCell j) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases h:k=0
  · simp only [transverseCell,orderedTorusTransverse,if_pos h];exact measurable_const
  · simp only [transverseCell,orderedTorusTransverse,if_neg h]
    exact measurable_const.mul ((measurable_const.div
      ((measurable_id.pow_const (2:ℕ)).add measurable_const)).ennreal_ofReal)

def depthCover (n:ℕ) (z:Photon):= ∑ j∈Finset.range (n+1),M.transverseCell j z

theorem depthCover_m (n:ℕ) : Measurable (M.depthCover n) :=
  Finset.measurable_fun_sum _ fun j _=>M.transverseCell_m j

theorem depth_cover (p:M.Path) (hp:M.inside p) {n:ℕ} (hn:peak p≤(2:ℝ)^n)
    {t:ℝ} (ht:t∈Icc 0 M.T) (z:Photon) :
    ENNReal.ofReal (M.trans (p.val t) z^2)≤M.depthCover n z := by
  have v:=p.property _ ht
  obtain ⟨k,b,_⟩:=M.comparison (show p.val t∈Ioc (0:ℝ) 1 from ⟨v,hp t ht⟩)
  have r:M.leaf n≤M.width (p.val t):=by
    rw [leaf,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left ((inv_le_comm₀ (by positivity) v).mpr
      ((peak_controls M.ht p ht).trans hn)) M.ha.le).trans (M.width_low v (hp _ ht))
  obtain ⟨j,h,c,d⟩:=M.scales b r
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>M.transverseCell j z)
    (fun _ _=>bot_le) h)
  have a:M.pulse (p.val t)≤2*M.leaf j/M.a:=(le_div_iff₀ M.ha).mpr (by
    rw [mul_comm];exact le_trans (show M.a*M.pulse _≤_ from k) d)
  rw [M.transverse_entry,ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (M.pulse_pos v).le a 2)) (ENNReal.ofReal_le_ofReal ?_)
  unfold orderedTorusTransverse
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c zero_le_two)
        (norm_nonneg _)))) (by positivity)

end Model

end UV.OpticalMoment

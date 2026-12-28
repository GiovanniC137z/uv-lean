import UV.OpticalEndpointOrderedSource

/-! Each chord current has finite directional variance. Finiteness is pathwise and the control for the two primitive ends includes their diagonal terms. -/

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


theorem face_lp {p:M.Path} (hp:M.inside p) (t:ℝ) (d:Tip) :
    MemLp (fun z=>M.face false p (M.clip t) z d) 2 photonLaw := by
  have m : Measurable (fun z=>M.face false p (M.clip t) z d) :=
    M.face_m (p:=fun _=>p) (t:=fun _=>M.clip t) measurable_const measurable_const measurable_id d false
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  refine ⟨(m.norm.pow_const (2:ℕ)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  exact (M.face_cost hp (M.clip_in t) d false).trans_lt ENNReal.ofReal_lt_top

theorem source_lp {p:M.Path} (hp:M.inside p) (a:Address) (n:LiftIndex) (d:Option (Fin 3)) :
    MemLp (fun z=>M.sourceWave p a n z d) 2 photonLaw := by
  have m (i:Option (Fin 3)) : Measurable (fun z=>M.sourceWave p a n z i) :=
    M.source_m (p:=fun _=>p) (a:=fun _=>a) (n:=fun _=>n)
      measurable_const measurable_const measurable_const measurable_id i
  cases d with
  | none =>
    apply ((M.face_lp hp a.1 .gauss).norm.const_mul 2).mono' (m _).aestronglyMeasurable
    filter_upwards with z
    rw [sourceWave,norm_mul,mul_comm]
    gcongr
    exact (norm_sub_le ..).trans (by rw [M.placeWave_unit,M.placeWave_unit];norm_num)
  | some i =>
    let u:=M.cord a.2.1 a.2.2 n
    let r:=M.pulse (p.val (M.clip a.1))
    apply ((M.face_lp hp a.1 .space).norm.const_mul (‖u‖/‖r‖)).mono' (m _).aestronglyMeasurable
    filter_upwards with z
    have hi: |inner ℝ (M.projected z.1 i) u| ≤ ‖u‖ :=
      (abs_real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_right
        (M.projected_small ..) (norm_nonneg u)).trans_eq (one_mul _))
    simp only [sourceWave,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (by positivity) (M.flatMean_le ..)).trans ?_
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    simp only [u,r]
    ring

end Model

end UV.OpticalMoment

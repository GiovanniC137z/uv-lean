import UV.OpticalEndpointChords

/-! The same translated vertex may be used as a local contact, as the distinguished unsplit trace hop, or on either side of a split endpoint. -/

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

variable {X : Type} [MeasurableSpace X] {n : ℕ}

theorem vertex_local (H : M.Vertex X n) (q : M.Base X n) (t : ℝ) (ht : t∈Icc (0:ℝ) M.T)
    (k : Site) : ‖H.value (q,t,k)‖≤H.c*M.loss (q.1.val t) :=
  (H.spatial q t ht k).trans (mul_le_mul_of_nonneg_left (M.local_bound _ _) H.nn)

theorem vertex_trace (H : M.Vertex X n) :
    ∃ C : ℝ,0≤C ∧ ∀ q : M.Base X n,M.inside q.1→∀ t∈Icc (0:ℝ) M.T,
      (∫⁻ k,‖H.value (q,t,k)‖ₑ ∂Measure.count)≤ENNReal.ofReal (C*M.demand q.1 t) := by
  obtain ⟨C,h,b⟩:=M.trace_price
  refine ⟨H.c*C,mul_nonneg H.nn h,?_⟩
  intro q hp t ht
  obtain ⟨s,u⟩:=b _ (M.inside_point hp ht) (H.shift q)
  have a:=s.mul_left H.c
  rw [lintegral_count]
  simp only [←ofReal_norm_eq_enorm]
  refine (ENNReal.tsum_le_tsum fun k=>ENNReal.ofReal_le_ofReal (H.spatial q t ht k)).trans ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>mul_nonneg H.nn (M.envelope_nn _ _)) a,
    tsum_mul_left,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left u H.nn)

def localValue (H : Option (M.Vertex X n)) (q : M.Point X ℝ n) : ℂ :=
  match H with
  | none=>1
  | some h=>h.value q

def localPrice (H : Option (M.Vertex X n)) :=
  match H with
  | none=>(1:ℝ)
  | some h=>h.c

theorem price_pos (H : Option (M.Vertex X n)) : 0≤M.localPrice H := by
  cases H with
  | none=>exact zero_le_one
  | some h=>exact h.nn

theorem local_m (H : Option (M.Vertex X n)) : Measurable (M.localValue H) := by
  cases H with
  | none=>exact measurable_const
  | some h=>exact h.m

theorem local_point (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖≤M.localPrice H*M.loss (q.1.val t) := by
  cases H with
  | some a=>exact M.vertex_local a q t ht k
  | none=>
    rw [localValue,localPrice,norm_one,one_mul,loss]
    exact one_le_pow₀ (one_le_inv₀ (M.pulse_pos (q.1.property t ht)) |>.mpr
      (M.comparison (M.inside_point h ht)).2.2)

theorem local_visit (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖ₑ≤ENNReal.ofReal (M.localPrice H*M.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((M.local_point H q h ht k).trans
    (mul_le_mul_of_nonneg_left (M.loss_le (M.inside_point h ht)) (M.price_pos H)))

theorem local_square (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖ₑ^2≤ENNReal.ofReal (M.localPrice H^2*M.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (norm_nonneg _) (M.local_point H q h ht k) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (M.loss_square (M.inside_point h ht)) (sq_nonneg _)

end Model

end UV.OpticalMoment

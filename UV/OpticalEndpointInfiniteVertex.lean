import UV.OpticalEndpointInfiniteGaussian
import UV.OpticalEndpointInfiniteBlock

/-! Admissible translated spatial factors. The increment for the normalized photon marks is paid at their actual times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

structure Vertex where
  value : K.Point ℝ→ℂ
  m : Measurable value
  shift : K.Base→Spatial
  c : ℝ
  nn : 0≤c
  spatial : ∀ q : K.Base,K.M.inside q.1→∀ t∈Icc (0:ℝ) K.M.T,∀ k : Spatial,
    ‖value (q,t,k)‖≤c*(K.M.sliceLoss n (q.1.val t)*K.M.envelope (q.1.val t) (k+shift q))

theorem vertex_local (H : K.Vertex) (q : K.Base) (h : K.M.inside q.1)
    (t : ℝ) (ht : t∈Icc (0:ℝ) K.M.T) (k : Spatial) :
    ‖H.value (q,t,k)‖≤H.c*K.M.localLoss n (q.1.val t) :=
  (H.spatial q h t ht k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (K.M.local_bound _ _)
      (zero_le_one.trans (K.M.extra_one n (K.M.inside_point h ht)))) H.nn)

theorem vertex_trace (H : K.Vertex) :
    ∃ C : ℝ,0≤C ∧ ∀ q : K.Base,K.M.inside q.1→∀ t∈Icc (0:ℝ) K.M.T,
      (∫⁻ k,‖H.value (q,t,k)‖ₑ)≤ENNReal.ofReal (C*K.cost.demand q.1 t) := by
  refine ⟨H.c*(∫ k,K.M.spatialProfile k),mul_nonneg H.nn (integral_nonneg fun _=>exp_nonneg _),?_⟩
  intro q hp t ht
  have hr:=K.M.inside_point hp ht
  obtain ⟨i,b⟩:=K.M.spatial_trace n hr (H.shift q)
  have z:=zero_le_one.trans (K.M.extra_one n hr)
  simp only [←ofReal_norm_eq_enorm]
  refine (lintegral_mono fun k=>ENNReal.ofReal_le_ofReal (H.spatial q hp t ht k)).trans ?_
  rw [←ofReal_integral_eq_lintegral_ofReal (i.const_mul H.c)
    (ae_of_all _ fun _=>mul_nonneg H.nn (mul_nonneg z (K.M.envelope_nn _ _))),
    integral_const_mul,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b H.nn)

def localValue (H : Option (K.Vertex)) (q : K.Point ℝ) : ℂ :=
  match H with
  | none=>1
  | some h=>h.value q

def localPrice (H : Option (K.Vertex)) :=
  match H with
  | none=>(1:ℝ)
  | some h=>h.c

theorem price_pos (H : Option (K.Vertex)) : 0≤K.localPrice H := by
  cases H with
  | none=>exact zero_le_one
  | some h=>exact h.nn

theorem local_m (H : Option (K.Vertex)) : Measurable (K.localValue H) := by
  cases H with
  | none=>exact measurable_const
  | some h=>exact h.m

theorem local_point (H : Option (K.Vertex)) (q : K.Base) (h : K.M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) K.M.T) (k : Spatial) :
    ‖K.localValue H (q,t,k)‖≤K.localPrice H*K.M.localLoss n (q.1.val t) := by
  cases H with
  | some a=>exact K.vertex_local a q h t ht k
  | none=>
    rw [localValue,localPrice,norm_one,one_mul]
    exact K.M.local_loss_one n (K.M.inside_point h ht)

theorem local_visit (H : Option (K.Vertex)) (q : K.Base) (h : K.M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) K.M.T) (k : Spatial) :
    ‖K.localValue H (q,t,k)‖ₑ≤ENNReal.ofReal (K.localPrice H*K.cost.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((K.local_point H q h ht k).trans
    (mul_le_mul_of_nonneg_left (K.M.local_loss_rate n (K.M.inside_point h ht)) (K.price_pos H)))

theorem local_square (H : Option (K.Vertex)) (q : K.Base) (h : K.M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) K.M.T) (k : Spatial) :
    ‖K.localValue H (q,t,k)‖ₑ^2≤ENNReal.ofReal (K.localPrice H^2*K.cost.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (norm_nonneg _) (K.local_point H q h ht k) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (K.M.local_loss_squared n (K.M.inside_point h ht)) (sq_nonneg _)

end Fiber

end ContinuousLoop

end UV.OpticalMoment

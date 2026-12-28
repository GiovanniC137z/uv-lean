import UV.OpticalEndpointHopMaxShell
import UV.OpticalEndpointHopMaxSlide

/-! A simultaneous bound at every time, obtained from a coarser dyadic time grid on each frequency window. The cardinality is 32ⁿ while the squared modulus is 64⁻ⁿ. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
namespace Window
open Gap

def largeC := 2*(1+2/separation)^2
def smallC := 2*(1/separation)^2
theorem largeC_nn : 0≤largeC := by unfold largeC;positivity
theorem smallC_nn : 0≤smallC := by unfold smallC;positivity

structure Data (T:ℝ) where
  f : ℝ→ℂ
  c : Continuous f
  B : ℝ
  b : ∀ t,‖f t‖≤B
  modSq : ∀ n,∀ t∈Icc 0 T,‖diff f (delta T n) t‖^2≤B^2*(1/64:ℝ)^n

variable {T:ℝ} (ht:0<T) (d:Data T)

theorem Data.nn : 0≤d.B := (norm_nonneg _).trans (d.b 0)

def radius (T:ℝ) (n:ℕ) := (delta T n)⁻¹

theorem radius_nn (ht:0<T) (n:ℕ) : 0≤radius T n := (inv_pos.mpr (narrow ht n).1).le

theorem in_radius {ν:ℝ} {n:ℕ} (h:|ν*delta T n|∈Icc (1/512:ℝ) 1) (ht:0<T) :
    ν∈Icc (-(radius T n)) (radius T n) := by
  apply abs_le.mp
  rw [radius,←one_div,le_div_iff₀ (narrow ht n).1,←abs_of_pos (narrow ht n).1,←abs_mul]
  exact h.2

theorem sq_price {a b u x h g:ℝ} (ha:0≤a) (hb:0≤b)
    (h1:h≤g) (c:separation*x≤2*b*h+u) (d:a≤x+b*g) :
    a^2≤largeC*(b*g)^2+smallC*u^2 := by
  have s:0<separation:=sep_pos
  have y:x≤(2*b*g+u)/separation := (le_div_iff₀ s).mpr (by nlinarith)
  have z:a≤(1+2/separation)*(b*g)+(1/separation)*u := by
    refine (d.trans (add_le_add y le_rfl)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ ha z 2).trans ?_
  unfold largeC smallC
  nlinarith only [sq_nonneg ((1+2/separation)*(b*g)-(1/separation)*u)]

def fluctuation (n i:ℕ) (ν:ℝ) :=
  ‖intervalAmplitude 0 (grid T (5*n) i) (diff d.f (delta T n)) ν‖^2

include ht in
theorem stencil {ν t:ℝ} (u:t∈Icc 0 T) {n:ℕ} (h:|ν*delta T n|∈Icc (1/512:ℝ) 1) :
    ∃ i∈Finset.range (2^(5*n)),‖intervalAmplitude 0 t d.f ν‖^2 ≤
      largeC*(d.B*mesh T n)^2+smallC*fluctuation d n i ν := by
  obtain ⟨i,a,m⟩:=grid_cover u (5*n)
  let x:=grid T (5*n) i
  have c:|t-x|≤mesh T n := by
    rw [abs_of_nonneg (sub_nonneg.mpr m.1),large_step,←grid_length T (5*n) i]
    exact sub_le_sub m.2 le_rfl
  refine ⟨i,Finset.mem_range.mpr a,sq_price (norm_nonneg _) d.nn (x:=‖intervalAmplitude 0 x d.f ν‖) (narrow ht n).2 ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (turn h) (norm_nonneg _)).trans
      (slide_bound d.c d.b ν x (narrow ht n).1)
  exact (point_near d.c d.b ν x t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left c d.nn))

end Window

end Hopping

end UV.OpticalMoment

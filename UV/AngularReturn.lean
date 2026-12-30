import UV.AngularPenalty

/-! Uniform lower bound for a closed charged word with an arbitrary
number of nonnegative radial powers, including a single edge. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

def floorAt (P t x : ℝ) := (2*x)^(-P)/(64*√t)

theorem penalty_small {x t : ℝ} (hx : 0<x) (ht : 0<t)
    (hc : 512*(n:ℝ)*t≤x^2) (P : ℝ) :
    (∑ _i : Fin n, ENNReal.ofReal (pen P x)*ENNReal.ofReal (8*√t)) ≤
      ENNReal.ofReal (floorAt P t x) := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    pen,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  · apply ENNReal.ofReal_le_ofReal
    unfold floorAt
    have hs := sqrt_pos.mpr ht
    field_simp
    rw [sq_sqrt ht.le]
    linarith only [hc]

theorem floor_bound {J : AngularCharge} (b : ChargedBasis J)
    {x t : ℝ} (hx : x∈Ioc 0 (1/2)) (ht : 0<t)
    (hl : t*loss J x ≤ 1/4) (P : ℝ) :
    ENNReal.ofReal (floorAt P t x) + ENNReal.ofReal (floorAt P t x) ≤
      weight P (2*x)*heat (data b) t x x := by
  have hx0 := hx.1
  have hp : 0≤floorAt P t x := by unfold floorAt;positivity
  rw [←ENNReal.ofReal_add hp hp,weight,heat,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_left (diagonal_lower b ht hx hl) (by positivity))
  unfold floorAt
  exact le_of_eq (by ring)

theorem return_lower {J : AngularCharge} (b : ChargedBasis J)
    {p u : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i)
    {x t : ℝ} (hx : x∈Ioc 0 (1/2)) (he : ∑ i,u i = t)
    (hl : t*loss J x ≤ 1/4) (hc : 512*(n:ℝ)*t≤x^2) :
    ENNReal.ofReal (floorAt (∑ i,p i) t x) ≤
      ∫⁻ z,radialWordWeight p (prepend x z)*path (data b) u x x z ∂cube n := by
  have ht : 0<t := he ▸ Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hx1 : x∈R := ⟨hx.1,by linarith [hx.2]⟩
  have h := charge_all b p u hp hu hx1
  rw [he] at h
  let P := ∑ i,p i
  have hp0 := ENNReal.ofReal_ne_top (r:=floorAt P t x)
  apply ENNReal.le_of_add_le_add_right hp0
  exact (floor_bound b hx ht hl P).trans (h.trans (add_le_add le_rfl (penalty_small hx.1 ht hc P)))

end UV.AngularWord

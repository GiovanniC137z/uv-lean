import UV.NeutralGaussianFree
import UV.NeutralStep

/-! Pointwise heat equation for the regular half-line solution,
with a continuous time derivative at the singular radial endpoint. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

def P (t x y : ℝ) := G t x y * B (z t x y)
def Px (t x y : ℝ) := G t x y * slopeX t x y * B (z t x y) +
  G t x y * (B₁ (z t x y)*(y/(2*t)))
def Pt (t x y : ℝ) := G t x y*slopeT t x y*B (z t x y) -
  G t x y*(E (z t x y)-B (z t x y))/t

theorem P_cont (t y : ℝ) : Continuous (fun x => P t x y) := by
  have hG : Continuous (fun x => G t x y) := by unfold G;fun_prop
  exact hG.mul (B_cont.comp (f:=fun x => z t x y) (by unfold z;fun_prop))

theorem P_time {t : ℝ} (ht : 0<t) (x y : ℝ) :
    HasDerivAt (fun s => P s x y) (Pt t x y) t := by
  by_cases h : x*y=0
  · simp only [P,Pt,z,h,zero_div,B_zero,E_zero,mul_zero,sub_zero]
    exact hasDerivAt_const _ _
  have hq : z t x y≠0 := div_ne_zero h (by positivity)
  have he := (B_der hq).comp t (z_t ht x y)
  convert (G_t ht x y).mul he using 1
  simp only [Pt,B₁,Function.comp_apply]
  field_simp
  ring

theorem P_space {t x y : ℝ} (ht : 0<t) (hx : 0<x) (hy : 0<y) :
    HasDerivAt (fun r => P t r y) (Px t x y) x :=
  (G_x ht x y).mul ((B_der (z_pos ht hx hy).ne').comp x (z_x t x y))

theorem P_equation {t x y : ℝ} (ht : 0<t) (hx : 0<x) (hy : 0<y) :
    HasDerivAt (fun r => Px t r y) (V x*P t x y+Pt t x y) x := by
  have hq := (z_pos ht hx hy).ne'
  have hG := G_x ht x y
  have hS := slopeX_x t x y
  have hB := (B_der hq).comp x (z_x t x y)
  have hB' := (B₁_der hq).comp x (z_x t x y)
  convert ((hG.mul hS).mul hB).add (hG.mul (hB'.mul_const (y/(2*t)))) using 1
  simp only [V,P,Pt,Function.comp_apply,Pi.mul_apply]
  have hrel : E (z t x y)-B (z t x y) = B₁ (z t x y)*z t x y :=
    (div_mul_cancel₀ _ hq).symm
  rw [hrel]
  unfold slopeX slopeT z
  field_simp
  ring

theorem Pt_cont {t x : ℝ} (ht : 0<t) (y : ℝ) :
    ContinuousAt (fun a : ℝ × ℝ => Pt a.1 a.2 y) (t,x) := by
  have hz : ContinuousAt (fun a : ℝ × ℝ => z a.1 a.2 y) (t,x) := by
    unfold z
    fun_prop (disch:=dsimp; positivity)
  have hb := B_cont.continuousAt.comp hz
  have he := (E_der _).continuousAt.comp hz
  have hg : ContinuousAt (fun a : ℝ × ℝ => G a.1 a.2 y) (t,x) := by
    unfold G
    fun_prop (disch:=dsimp; positivity)
  have hs : ContinuousAt (fun a : ℝ × ℝ => slopeT a.1 a.2 y) (t,x) := by
    unfold slopeT
    fun_prop (disch:=dsimp; positivity)
  exact ((hg.mul hs).mul hb).sub ((hg.mul (he.sub hb)).div continuousAt_fst ht.ne')

end UV.NeutralGaussian

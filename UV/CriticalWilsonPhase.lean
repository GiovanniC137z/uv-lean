import UV.CriticalWilsonGradient
import UV.CriticalWilsonDirection

/-! Derivative of the complete Wilson chord, keeping the starting point fixed and differentiating the lifted displacement before summation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)
open UV.RelativeSoft.Chord
open scoped RealInnerProductSpace
variable (i j:Fin 4) (u:UnitVector V)

def slopeChord (A:V→V) (x z:V) (u:UnitVector V):=
  ∫ t in (0:ℝ)..1, (⟪u.val,A (x+t • z)⟫ + t*⟪z,fderiv ℝ A (x+t • z) u.val⟫)

def Gradient (σ:ℝ) (A:V→V) (Q:ℝ): Prop:=
  ∀ (x z:V) (k:Fin 4),|slopeChord A x z (osAxis k)|≤Q*(1+(‖z‖/σ)^2)

variable {A:V→V} (ha:ContDiff ℝ ∞ A) (e:ℝ)
include ha

theorem segment_deriv (x z:V) (t:ℝ):
    HasDerivAt (fun b:ℝ=>line A x (z+b • u.val))
      (slopeChord A x (z+t • u.val) u) t:=by
  have d:HasDerivAt (fun b:ℝ=>line A x ((z+t • u.val)+b • u.val))
      (slopeChord A x (z+t • u.val) u) 0:=
    endpoint_gradient (ha.of_le (by simp)) x _ u
  rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
  simpa only [zero_add,zero_smul,add_zero,add_smul,add_assoc] using d

def chordSlope (e:ℝ) (A:V→V) (x z:V) (u:UnitVector V):ℂ:=
  chordPhase e A x z*((e*slopeChord A x z u:ℝ)*Complex.I)

theorem chord_deriv (x z:V) (t:ℝ):
    HasDerivAt (fun b:ℝ=>chordPhase e A x (z+b • u.val))
      (chordSlope e A x (z+t • u.val) u) t:=by
  exact ((((segment_deriv u ha x z t).const_mul e).ofReal_comp).mul_const Complex.I).cexp

def entrySlope (σ e:ℝ) (A:V→V) (x z:V) (i j:Fin 4) (u:UnitVector V):ℂ:=
  chordSlope e A x z u*spinKernel σ z i j+chordPhase e A x z * spinSlope i j u σ z

include hs in
theorem lift_deriv (x z:V) (t:ℝ):
    HasDerivAt (fun b:ℝ=>liftedEntry σ e A x (z+b • u.val) i j)
      (entrySlope σ e A x (z+t • u.val) i j u) t:=
  (chord_deriv u ha e x z t).mul (spin_deriv hs i j u z t)

omit ha in
theorem chord_slope_size (x z:V):
    ‖chordSlope e A x z u‖=|e| * |slopeChord A x z u|:=by
  rw [chordSlope,norm_mul,chordPhase_norm,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul]


end UV.CriticalWilson

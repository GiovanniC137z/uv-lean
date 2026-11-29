import UV.ContinueTwoBandFourierLiftStep

/-! If the continuum gauge field descends to the spatial torus, the
adjoint link is the Wilson phase along the same directed lift. The
two band slots then see the same connection on the actual spacetime path. -/

noncomputable section
open scoped ComplexConjugate

namespace UV.SectorPlane

def twoBandSpatiallyPeriodic (a b c : ℝ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) : Prop :=
  ∀ t x w, A (t,x+repairTorusMomentum a b c w) = A (t,x)

theorem twoBand_spatial_wilson_reverse {a b c : ℝ} {A : TwoBandPoint → Spatial →L[ℝ] ℝ}
    (hA : twoBandSpatiallyPeriodic a b c A) (q t : ℝ) (w : TwoBandWinding) (x y : Spatial) :
    let z := y-x+repairTorusMomentum a b c w
    conj (twoBandSpatialWilson A q t y (-z)) = twoBandSpatialWilson A q t x z := by
  intro z
  let D := repairTorusMomentum a b c w
  have hz : x+z = y+D := by unfold z D; abel
  have coord (s : ℝ) : (y+s • (-z))+D = x+(1-s) • z := by
    rw [sub_smul,one_smul,smul_neg]
    have e : y + D = x + z := hz.symm
    calc
      _ = (y+D) - s • z := by abel
      _ = _ := by rw [e]; abel
  let f := fun s : ℝ => A (t,x+s • z) z
  have H (s : ℝ) : A (t,y+s • (-z)) (-z) = -f (1-s) := by
    rw [←hA t (y+s • (-z)) w,show y+s • (-z)+repairTorusMomentum a b c w = _ from coord s,map_neg]
  have he : (∫ s in (0:ℝ)..1, A (t,y+s • (-z)) (-z)) = -(∫ s in (0:ℝ)..1, f s) := by
    simp_rw [H]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
    norm_num
  unfold twoBandSpatialWilson
  rw [he,←Complex.exp_conj]
  congr 1
  simp [f]

def twoBandDirectedLinkAction (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (φ : TwoBandPoint → ℝ)
    (a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) : ℝ :=
  let z := (twoBandLiftedStep a b c w x y).2
  (∫ τ in x.1..y.1, φ (τ,x.2)) + ∫ s in (0:ℝ)..1, A (y.1,x.2+s • z) z

theorem twoBand_periodic_link_phase (upper : Bool) {A : TwoBandPoint → Spatial →L[ℝ] ℝ}
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {a b c : ℝ} (hA : twoBandSpatiallyPeriodic a b c A)
    (q : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) :
    twoBandLiftedPhase upper A φ q a b c w x y = Complex.exp (Complex.I * (q:ℂ) *
      (twoBandDirectedLinkAction A φ a b c w x y : ℝ)) := by
  have hrev := twoBand_spatial_wilson_reverse hA q y.1 w x.2 y.2
  have h (s : Bool) :
      (if s then twoBandSpatialWilson A q y.1 x.2 (twoBandLiftedStep a b c w x y).2
        else conj (twoBandSpatialWilson A q y.1 y.2 (-(twoBandLiftedStep a b c w x y).2))) =
        twoBandSpatialWilson A q y.1 x.2 (twoBandLiftedStep a b c w x y).2 := by
    cases s
    · exact hrev
    · rfl
  rw [twoBandLiftedPhase,h,twoBand_onsite_transport_integral hφ,intervalIntegral.integral_symm x.1 y.1]
  unfold twoBandSpatialWilson twoBandDirectedLinkAction
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

end UV.SectorPlane

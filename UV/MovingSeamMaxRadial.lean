import UV.MovingSeamMaxSpatial

/-! Bounded representatives of smooth radial data, constant past each endpoint. Both the wall barrier and the physical exponential mark use this same construction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def retract (x : ℝ) := min 1 (max 0 x)

theorem retract_c : Continuous retract := continuous_const.min (continuous_const.max continuous_id)

theorem retract_mem (x : ℝ) : retract x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem retract_eq (hx : x ∈ Icc (0:ℝ) 1) : retract x = x := by
  rw [retract,max_eq_right hx.1,min_eq_right hx.2]

def restrictRadial (φ : ℝ → ℝ) (x : ℝ) := φ (retract x)

theorem restrict_c (hc : Continuous φ) : Continuous (restrictRadial φ) := hc.comp retract_c

theorem restrict_small (hc : Continuous φ) : Small (restrictRadial φ) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s:=Icc (0:ℝ) 1))
  exact ⟨(restrict_c hc).measurable,C,fun x =>
    (Real.norm_eq_abs _).symm.trans_le (hC _ (retract_mem x))⟩

def positiveTest (φ : ℝ → ℝ) (hc : Continuous φ) (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x) : Test where
  f := restrictRadial φ
  m := (restrict_c hc).measurable
  nn x := hn _ (retract_mem x)
  bound := by
    obtain ⟨C,h⟩ := (restrict_small hc).cap
    exact ⟨C,fun x => (le_abs_self _).trans (h x)⟩

def exponential (b c : ℝ) : Probe where
  H := positiveTest (fun r => exp (b*r+c))
    (by fun_prop) (fun _ _ => exp_nonneg _)
  p r := exp (b*r+c)
  q r := exp (b*r+c)*b
  d r := exp (b*r+c)*b*b
  read r hr := by simp only [positiveTest,restrictRadial,retract_eq (Ioo_subset_Icc_self hr)]
  dp r := by simpa using (((hasDerivAt_id' r).const_mul b).add_const c).exp
  dq r := by simpa using ((((hasDerivAt_id' r).const_mul b).add_const c).exp.mul_const b)
  cd := by fun_prop

theorem exp_cont (b c : ℝ) : Continuous (exponential b c).H.f :=
  restrict_c (φ:=fun r => exp (b*r+c)) (by fun_prop)

theorem exp_agrees (b c : ℝ) : (exponential b c).agrees
    (fun r => (exponential b c).H.f r * b) := by
  intro r hr
  dsimp only
  rw [(exponential b c).read r hr]
  rfl

theorem charged_interior : ∀ᵐ r ∂f.marginalLaw, r ∈ Ioo (0:ℝ) 1 := by
  rw [f.marginal_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le radial_in

end UV.MovingChargedDepth.Maximal

import UV.CTRootedRadial

/-! Restore the two incidences of a photon separately. A Coulomb
endpoint retains its own signed high-frequency primitive. The photon
covariance here has no soft factor in its numerator. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

open scoped RealInnerProductSpace
variable {v : ℝ}

theorem ct_transverse_readout (L : CTReadout P) (z : ℂ) (ν : ℝ) (p : Spatial)
    (X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) :
    let k := thinSpatialPoint ν p
    L.value (ctSelectedMode z k k X e) =
      min 1 (Real.sqrt (ν^2+‖p‖^2)) • L.value (ctNormalizedMode z k k X e) := by
  intro k
  rw [ct_selected_mode_factor z k k X e (fun _ _ => rfl),L.scale,←thinSpatialPoint_norm_sq ν p,
    Real.sqrt_sq (norm_nonneg _)]

theorem ct_scalar_readout (L : CTReadout P) (z : ℂ) (ν : ℝ) (p : Spatial)
    (X : ThinCurrentPlane) (c : GradedGaugeCutoff v) :
    let k := thinSpatialPoint ν p
    let d := thinSpatialPoint 0 p
    L.value ((1-c.theta ν) • ctSelectedMode z k d X rootedCarrier) =
      RootedScalarEnd.low.factor c ‖p‖ ν • L.value (ctNormalizedMode z k d X rootedCarrier) := by
  intro k d
  have hd : ‖d‖ = ‖p‖ := by
    have h := thinSpatialPoint_norm_sq 0 p
    unfold d
    nlinarith [norm_nonneg (thinSpatialPoint 0 p),norm_nonneg p]
  rw [ct_selected_mode_factor z k d X rootedCarrier (rooted_scalar_wedge ν p),L.scale,L.scale,
    smul_smul,hd,RootedScalarEnd.factor,mul_comm]

theorem ct_longitudinal_readout (L : CTReadout P) (z : ℂ) (ν : ℝ) (p : Spatial)
    (c : GradedGaugeCutoff v) :
    let k := thinSpatialPoint ν p
    let d := thinSpatialPoint 0 p
    L.value (fun Y h => (c.theta ν / ν) • (z*(⟪d,h⟫:ℂ)*thinPlaneWave k Y)) =
      RootedScalarEnd.longitudinal.factor c ‖p‖ ν • L.value (ctRawMode z k (ctAxis d)) := by
  intro k d
  have hd : ‖d‖ = ‖p‖ := by
    have h := thinSpatialPoint_norm_sq 0 p
    unfold d
    nlinarith [norm_nonneg (thinSpatialPoint 0 p),norm_nonneg p]
  rw [← L.scale]
  apply congrArg L.value
  funext Y h
  have he : ⟪d,h⟫ = ‖p‖ * ⟪(ctAxis d).val,h⟫ := by
    rw [←hd,←real_inner_smul_left,ct_axis_recover]
  simp only [Pi.smul_apply,RootedScalarEnd.factor,he,Complex.real_smul,ctRawMode,
    Complex.ofReal_div,Complex.ofReal_mul]
  ring

namespace RootedPhotonLine

def bare (a : ℝ) (x : OSFourSpace) (line : RootedPhotonLine) :=
  let z := orderedPhotonChart x
  match line with
  | .transverse i j => orderedSpatialProjector i j z.2 * Real.exp (-(2*a*‖z.2‖)) /
      (z.1^2+‖z.2‖^2)
  | .coulomb _ _ => Real.exp (-(2*a*‖z.2‖)) / ‖z.2‖^2

def insertion (c : GradedGaugeCutoff v) (x : OSFourSpace) (line : RootedPhotonLine) (side : Bool) :=
  let z := orderedPhotonChart x
  match line with
  | .transverse _ _ => min 1 (Real.sqrt (z.1^2 + ‖z.2‖^2))
  | .coulomb l r => if side then l.factor c ‖z.2‖ z.1 else r.factor c ‖z.2‖ (-z.1)

theorem both_ends (line : RootedPhotonLine) (c : GradedGaugeCutoff v) (a : ℝ) (x : OSFourSpace) :
    line.value c a x = line.bare a x * ∏ side, line.insertion c x side := by
  cases line <;> simp only [value,bare,Fintype.prod_bool,insertion,if_true,Bool.false_eq_true,if_false,
    orderedTransverseEnvelope] <;> ring

end RootedPhotonLine

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}

def ctBareLines (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (a : ℝ) (b : Fin n → OSFourSpace) (q : B.Chord → OSFourSpace) : ℂ :=
  (∏ e, (line e).bare a (B.flow b q e) : ℝ)

def ctInsertion (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine) (c : GradedGaugeCutoff v)
    (b : Fin n → OSFourSpace) (q : B.Chord → OSFourSpace) (i : E × Bool) : ℝ :=
  (line i.1).insertion c (B.flow b q i.1) i.2

theorem ct_photon_sewing (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (c : GradedGaugeCutoff v) (a : ℝ) (b : Fin n → OSFourSpace) (q : B.Chord → OSFourSpace) :
    rootedPhotonProduct B line c a b q = ctBareLines B line a b q * ((∏ i, ctInsertion B line c b q i : ℝ) : ℂ) := by
  simp only [rootedPhotonProduct,RootedPhotonLine.both_ends,prod_mul_distrib,ctBareLines,
    Fintype.prod_prod_type,ctInsertion,Complex.ofReal_mul]

end UV.SectorPlane

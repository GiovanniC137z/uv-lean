import UV.CTPhotonMixed

/-! The two measured ends of a continuum photon carry opposite incident
frequencies. Only the free propagator contains the harmonic-mode omission. -/
noncomputable section
open Real
namespace UV.SectorPlane.CTPhoton

/-- The unmeasured Coulomb or transverse propagator in the sector chart.
The transverse numerator is evaluated on the two spatial unit directions. -/
def bare (e : CTPhoton) (q : OSFourSpace) : ℝ :=
  let y := orderedPhotonChart q
  let p := ‖y.2‖
  if p = 0 then 0 else
    match e with
    | .transverse i j => orderedSpatialProjector i j y.2 / (y.1^2 + p^2)
    | .coulomb _ _ => 1 / p^2

/-- One measured vertex factor. The end flag selects the incident sign
and the corresponding scalar insertion independently of the open flag.
An open transverse end carries no soft factor. -/
def mark (e : CTPhoton) {v : ℝ} (g : GradedGaugeCutoff v) (a : ℝ)
    (s : Bool) (q : OSFourSpace) (end₂ : Bool) : ℝ :=
  let y := orderedPhotonChart q
  let p := ‖y.2‖
  let t := if end₂ then -y.1 else y.1
  exp (-(a*p)) * match e with
    | .transverse _ _ => if s then 1 else min 1 (√(t^2+p^2))
    | .coulomb l r => scalar g (if end₂ then r else l) s t p

private theorem transverse_split (s : Bool) (t p : ℝ) :
    transverseEnd s t p =
      (if s then 1 else min 1 (√(t^2+p^2))) / √(t^2+p^2) := by
  cases s <;> simp [transverseEnd]

/-- The mixed line used in the integrability estimates is exactly the
product obtained by sewing the two measured ends with the bare covariance.
This equality holds before taking absolute values, including at zero. -/
theorem value_eq (e : CTPhoton) {v : ℝ} (g : GradedGaugeCutoff v) (a : ℝ)
    (s d : Bool) (q : OSFourSpace) :
    e.value g a s d q = e.bare q * (e.mark g a s q false * e.mark g a d q true) := by
  unfold value bare mark
  dsimp only
  generalize orderedPhotonChart q = y
  generalize ‖y.2‖ = p
  by_cases h : p = 0
  · simp only [if_pos h,zero_mul]
  rw [if_neg h,if_neg h]
  have heat : exp (-(2*a*p)) = exp (-(a*p)) * exp (-(a*p)) := by
    rw [←exp_add]
    congr 1
    ring
  have den : y.1^2 + p^2 = (√(y.1^2+p^2))^2 := (sq_sqrt (by positivity)).symm
  rw [heat]
  cases e with
  | transverse i j =>
    simp only [endpoint,transverse_split,Bool.false_eq_true,if_false,if_true,neg_sq]
    rw [show orderedSpatialProjector i j y.2 / (y.1^2 + p^2) =
      orderedSpatialProjector i j y.2 / (√(y.1^2+p^2))^2 by rw [←den]]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  | coulomb l r =>
    simp only [endpoint,Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,← inv_pow]
    ring

end UV.SectorPlane.CTPhoton

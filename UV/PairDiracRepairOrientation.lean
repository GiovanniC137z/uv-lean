import UV.PairDiracRepairWiring

/-! Concrete oriented marks use the actual reciprocal mode and its independent angular frequency. Every mark may take its own unit-interval coordinate, including repeated marks at the same photon transfer. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {n m : ℕ} (M : Model) (i : Fin n) (b : Kind) (r : Bool)

def signed (r : Bool) (k : K) := if r then -k else k
def signedFreq (r : Bool) (ν : ℝ) := if r then -ν else ν

structure Polarization (M : Model) (b : Kind) (r : Bool) where
  val : Site → UnitVector Spatial
  aligned : ∀ j,b=.coulomb →
      signed r (orderedTorusMomentum M.δ j) =
        ‖signed r (orderedTorusMomentum M.δ j)‖ • (val j).val
  transverse : ∀ j,b=.transverse →
      ⟪signed r (orderedTorusMomentum M.δ j),(val j).val⟫ = 0

def radial (p : K) (u : UnitVector Spatial) : UnitVector Spatial :=
  if h : p=0 then u else ⟨‖p‖⁻¹ • p,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem radial_identity (p : K) (u : UnitVector Spatial) :
    p=‖p‖ • (radial p u).val := by
  unfold radial
  split_ifs with h
  · simp [h]
  · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) p).symm

def radial_axis (u : UnitVector Spatial) : Polarization M .coulomb r where
  val j := radial (signed r (orderedTorusMomentum M.δ j)) u
  aligned _ _ := radial_identity _ u
  transverse _ he := by cases he

abbrev Cube (m : ℕ) := Fin m → ℝ

variable {M b r}

def directed (u : Polarization M b r) (s : Fin m) : Leg (Sample n (Cube m)) where
  kind := b
  mode z := (z.1 i).1
  measurable := (measurable_pi_apply i |>.comp measurable_fst).fst
  momentum j := signed r (orderedTorusMomentum M.δ j)
  direction := u.val
  aligned := u.aligned
  transverse := u.transverse
  freq z := signedFreq r (z.1 i).2
  freq_meas := by
    cases r <;> simp [signedFreq] <;> fun_prop
  fraction z := max 0 (min 1 (z.2 s))
  fraction_meas := by fun_prop
  inside _ := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem directed_wired (u : Polarization M b r) (s : Fin m) :
    Wired M i b none [directed i u s] := by
  refine Wired.mark _ rfl (fun z => ?_) (fun z => ?_)
  · change ‖signed r (orderedTorusMomentum M.δ (z.1 i).1)‖ = _
    cases r <;> simp [signed]
  change |signedFreq r (z.1 i).2| = _
  cases r <;> simp [signedFreq]

theorem unit_coordinate (u : Polarization M b r) (s : Fin m) (q : Momenta (Fin n)) :
    ∀ᵐ x ∂twoBandPathFractions m,(directed i u s).fraction (q,x)=x s := by
  have h : ∀ᵐ x ∂twoBandPathFractions m,x s ∈ Icc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin m => (volume : Measure ℝ).restrict (Icc 0 1)) s).ae
        (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with x hx
  exact (congrArg (max (0:ℝ)) (min_eq_right hx.2)).trans (max_eq_right hx.1)

end UV.FixedShell

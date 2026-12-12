import UV.CTGaugeSewRoot
import UV.CTRootedVacuum

/-! Pointwise sewing before the momentum or position integral. The
length, intermediate positions, matrices and source directions are
arbitrary. No commutations between adjacent slot matrices are used. -/
noncomputable section
namespace UV.SectorPlane
open Matrix
open scoped Matrix.Norms.L2Operator ContDiff
variable {ι P : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Mat" => Matrix ι ι ℂ

def ctWilsonChain (Y : ℕ→ThinCurrentPlane) (B : ℕ→WilsonConnection) (A : ℕ→Mat) : ℕ→Mat
  | 0 => 1
  | n+1 => ctWilsonChain Y B A n * (wilsonLinkPhase (B n) (Y n) (Y (n+1)-Y n) • A n)

variable (Y : ℕ→ThinCurrentPlane)

theorem ct_wilson_chain_transform {B : ℕ→WilsonConnection} (hB : ∀ j, Continuous (B j))
    {α : ThinCurrentPlane→ℝ} (hc : ContDiff ℝ 1 α) (A : ℕ→Mat) (n : ℕ) :
    ctWilsonChain Y (fun j y => B j y + fderiv ℝ α y) A n =
      ((ctCharge Y α 0)⁻¹ * ctCharge Y α n) • ctWilsonChain Y B A n := by
  induction n with
  | zero => rw [inv_mul_cancel₀ (ct_charge_ne Y α 0),one_smul,ctWilsonChain,ctWilsonChain]
  | succ n ih =>
    rw [ctWilsonChain,ctWilsonChain,ih,wilson_link_gauge_covariant (hB n) hc,add_sub_cancel,
      smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,smul_smul]
    congr 1
    change _ * ((ctCharge Y α n)⁻¹ * _ * ctCharge Y α (n+1)) = _
    field_simp [ct_charge_ne]

/-- With the compensating external factors in place, the mixed jets
of a sewn word are exactly the original ones. -/
theorem ct_wilson_chain_open {B : P→ℕ→WilsonConnection} (hB : ∀ s j, Continuous (B s j))
    {α : P→ThinCurrentPlane→ℝ} (hc : ∀ s, ContDiff ℝ 1 (α s))
    (A : P→ℕ→Mat) (n : ℕ) (us : List P) :
    ctJet us (fun s => ctCompensator Y α 0 n s •
      ctWilsonChain Y (fun j y => B s j y + fderiv ℝ (α s) y) (A s) n) =
      ctJet us (fun s => ctWilsonChain Y (B s) (A s) n) := by
  congr 1
  funext s
  rw [ct_wilson_chain_transform Y (hB s) (hc s),ctCompensator,smul_smul]
  have e : ctCharge Y (α s) 0 * (ctCharge Y (α s) n)⁻¹ *
      ((ctCharge Y (α s) 0)⁻¹ * ctCharge Y (α s) n) = 1 := by field_simp [ct_charge_ne]
  rw [e,one_smul]

theorem ct_wilson_chain_closed {B : P→ℕ→WilsonConnection} (hB : ∀ s j, Continuous (B s j))
    {α : P→ThinCurrentPlane→ℝ} (hc : ∀ s, ContDiff ℝ 1 (α s))
    (A : P→ℕ→Mat) (n : ℕ) (hy : Y n = Y 0) (us : List P) :
    ctJet us (fun s => ctWilsonChain Y (fun j y => B s j y + fderiv ℝ (α s) y) (A s) n) =
      ctJet us (fun s => ctWilsonChain Y (B s) (A s) n) := by
  congr 1
  funext s
  have e : ctCharge Y (α s) n = ctCharge Y (α s) 0 := by simp [ctCharge,hy]
  rw [ct_wilson_chain_transform Y (hB s) (hc s),e,inv_mul_cancel₀ (ct_charge_ne _ _ _),one_smul]

/-- Actual time-domain vacuum factors, including arbitrary intervening
vertices. The measured primitive is common to every equal-charge slot. -/
theorem ct_measured_vacuum_chain {v : ℝ} (c : GradedGaugeCutoff v) (a ν : ℝ) (p : Spatial)
    (z : P→ℂ) {B : P→ℕ→WilsonConnection} (hB : ∀ s j, Continuous (B s j))
    (H : ℕ→GradedHopping ι) (m : ℝ) (t : ℕ→ℝ) (V : P→ℕ→Mat) (n : ℕ) (us : List P) :
    let A := fun s j => (H j).vacuumPropagator m (t j) * V s j
    let α := fun s => c.measuredMode a ν p (z s)
    ctJet us (fun s => ctCompensator Y α 0 n s •
      ctWilsonChain Y (fun j y => B s j y + fderiv ℝ (α s) y) (A s) n) =
      ctJet us (fun s => ctWilsonChain Y (B s) (A s) n) :=
  ct_wilson_chain_open Y hB (fun s => (c.mode_smooth a ν p (z s)).of_le (by norm_num)) _ _ _

/-- For a closed word of graded resolvents and arbitrary intervening
vertices, selecting the soft radial representative preserves the full
mixed source jet, including the zero-momentum case. -/
theorem ct_selected_resolvent_chain (z : P→ℂ) (k p X : ThinCurrentPlane)
    (e : UnitVector ThinCurrentPlane) (H : ℕ→GradedHopping ι) (m : ℝ) (ξ : ℕ→ℝ)
    (V : P→ℕ→Mat) (n : ℕ) (hy : Y n = Y 0) (us : List P) :
    let A := fun s j => (H j).resolvent m (ξ j) * V s j
    ctJet us (fun s => ctWilsonChain Y (fun _ =>
      if ‖p‖ ≤ 1 then rootedConnection (z s) k X e else rootedOriginalConnection (z s) k e)
      (A s) n) =
      ctJet us (fun s => ctWilsonChain Y (fun _ => rootedOriginalConnection (z s) k e)
        (A s) n) := by
  intro A
  by_cases hp : ‖p‖ ≤ 1
  · simp only [if_pos hp]
    have hB (s : P) (_j : ℕ) : Continuous (rootedOriginalConnection (z s) k e) := by
      unfold rootedOriginalConnection thinPlaneWave
      fun_prop
    exact ct_wilson_chain_closed Y hB (fun s => rooted_real_gauge_smooth (z s) k X e) A n hy us
  · simp only [if_neg hp]

end UV.SectorPlane

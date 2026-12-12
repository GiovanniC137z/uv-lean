import UV.CTGaugeSew
import UV.CTRootedProjection

/-! Localization before taking the source jet. For a general readout
the root insertion carries the two reciprocal endpoint phases. At a
position diagonal they agree, so each based density is invariant. -/
noncomputable section
namespace UV.SectorPlane
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix ι ι ℂ
local notation "Big" => Matrix (ι × J) (ι × J) ℂ

variable (Y : J→ThinCurrentPlane)

theorem ct_conjugate_block (α : ThinCurrentPlane→ℝ) (A : Big) (i j : J) :
    ctBlock (ctConjugate (Y ∘ Prod.snd) α A) i j =
      ((ctCharge Y α i)⁻¹*ctCharge Y α j) • ctBlock A i j := by
  ext a b
  simp only [ctBlock,submatrix_apply,ct_conjugate_entry,Matrix.smul_apply,smul_eq_mul,
    ctCharge,Function.comp_apply]
  ring

/-- The coincidence density is invariant at each position, before a
trace or position integral. The underlying inverse can be singular. -/
theorem ct_based_conjugate (α : ThinCurrentPlane→ℝ) (D T : Big) (k : J) :
    ctBlock ((ctConjugate (Y ∘ Prod.snd) α D)⁻¹ *
      ctConjugate (Y ∘ Prod.snd) α T) k k = ctBlock (D⁻¹*T) k k := by
  rw [ct_conjugate_inv,ct_conjugate_mul,ct_conjugate_block,
    inv_mul_cancel₀ (ct_charge_ne _ _ _),one_smul]

def ctRootCompensation (α : ThinCurrentPlane→ℝ) (k : J) (w : J→ℂ) (i : J) :=
  (ctCharge Y α i)⁻¹ * w i * ctCharge Y α k

theorem ct_root_projector_conjugate (α : ThinCurrentPlane→ℝ) (k : J) (w : J→ℂ) :
    ctRootProjector (ι:=ι) k (ctRootCompensation Y α k w) =
      ctConjugate (Y ∘ Prod.snd) α (ctRootProjector k w) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change ctBlock (ctRootProjector (ι:=ι) k (ctRootCompensation Y α k w)) i j a b =
    ctBlock (ctConjugate (Y ∘ Prod.snd) α (ctRootProjector (ι:=ι) k w)) i j a b
  rw [ct_conjugate_block,ct_root_projector_block,ct_root_projector_block]
  split
  · subst j
    simp only [ctRootCompensation,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp

omit [Fintype J] in
theorem ct_root_compensate_local (α : ThinCurrentPlane→ℝ) (k : J) :
    ctRootCompensation Y α k (Pi.single k 1) = Pi.single k 1 := by
  funext i
  by_cases e : i=k
  · subst i
    simp [ctRootCompensation,ct_charge_ne]
  · simp [ctRootCompensation,e]

variable {P : Type*} (α : P→ThinCurrentPlane→ℝ)

def ctGaugedRootLog (D T : P→Big) (k : J) (w : J→ℂ) (s : P) :=
  let D' := ctGaugeFamily (Y ∘ Prod.snd) α D
  let T' := ctGaugeFamily (Y ∘ Prod.snd) α T
  ∫ t in Icc (0:ℝ) 1, ctRelativeJacobi (ctPencil D' T' t)
    (fun z => T' z * ctRootProjector k (ctRootCompensation Y (α z) k w))
    (fun z => (D' z).det) s

theorem ct_gauged_root_log (D T : P→Big) (k : J) (w : J→ℂ) :
    ctGaugedRootLog Y α D T k w = ctRootLog D T k w := by
  funext s
  simp only [ctGaugedRootLog,ctRootLog,ctRelativeJacobi,ctPencil,ctGaugeFamily,
    ct_root_projector_conjugate,ct_conjugate_mul,ct_conjugate_pencil,ct_conjugate_det]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem ct_gauged_root_variation {D T : P→Big} (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (us : List P) (k : J) (w : J→ℂ) {x : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t x)) :
    ctJet us (ctGaugedRootLog Y α D T k w) x =
      ∫ t in Icc (0:ℝ) 1, ∑ j, w j *
        (ctBlock ((CTVariation.mixed us).eval (ctPencil D T t) T x) k j).trace := by
  rw [ct_gauged_root_log,ct_root_log_jet hD hT _ _ _ hu]

/-- A position-diagonal insertion requires no endpoint compensator.
The transformed and original complete based mixed jets agree. -/
theorem ct_local_gauge_jet (D T : P→Big) (us : List P) (k : J) :
    ctJet us (ctRootLog (ctGaugeFamily (Y ∘ Prod.snd) α D)
      (ctGaugeFamily (Y ∘ Prod.snd) α T) k (Pi.single k 1)) =
      ctJet us (ctRootLog D T k (Pi.single k 1)) := by
  rw [←ct_gauged_root_log Y α D T]
  congr 1
  funext s
  simp only [ctGaugedRootLog,ct_root_compensate_local,ctRootLog]

end UV.SectorPlane

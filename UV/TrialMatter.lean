import UV.TrialGaugeFermion

/-! The two independent spinor slots are restricted to componentwise
conjugates only after forming the ordered density. Work with values and
first derivatives at a single point on one fixed reference support. -/
noncomputable section
namespace UV.SectorPlane.Trial
variable {A : Type*} [Ring A] [Algebra ℝ A]

structure Jet (A : Type*) where
  row : A
  col : A
  grad : Slots A

def covariant (I : A) (e : ℝ) (V : Slots A) (p : Jet A) (μ : Fin 4) :=
  p.grad μ + e • (I * V μ * p.col)

def ordered (I : A) (γ : Slots A) (e m : ℝ) (V : Slots A) (p : Jet A) :=
  p.row * ((∑ μ, I * γ μ * covariant I e V p μ) - m • p.col)

def matter (I : A) (γ γs : Slots A) (e m : ℝ) (V : Slots A) (p ps : Jet A) :=
  (1/2:ℝ) • (ordered I γ e m V p + ordered (-I) γs e m V ps)

def conjugateJet (C : A ≃ₐ[ℝ] A) (p : Jet A) : Jet A :=
  ⟨C p.row,C p.col,fun μ => C (p.grad μ)⟩

theorem restrict_matter (C : A ≃ₐ[ℝ] A) (I : A) (γ : Slots A) (e m : ℝ)
    (V : Slots A) (p : Jet A) (hi : C I = -I) (hv : ∀ μ, C (V μ) = V μ) :
    matter I γ (fun μ => C (γ μ)) e m V p (conjugateJet C p) =
      (1/2:ℝ) • (ordered I γ e m V p + C (ordered I γ e m V p)) := by
  simp only [matter,ordered,covariant,conjugateJet,map_sum,map_add,map_mul,map_sub,map_smul,hi,hv]

theorem real_matter (C : A ≃ₐ[ℝ] A) (hc : Function.Involutive C)
    (I : A) (γ : Slots A) (e m : ℝ) (V : Slots A) (p : Jet A)
    (hi : C I = -I) (hv : ∀ μ, C (V μ) = V μ) :
    let L := matter I γ (fun μ => C (γ μ)) e m V p (conjugateJet C p)
    C L = L := by
  dsimp only
  rw [restrict_matter C I γ e m V p hi hv,map_smul,map_add,hc _,add_comm]

def scaleJet (r : ℝ) (p : Jet A) : Jet A := ⟨r • p.row,r • p.col,r • p.grad⟩

theorem source_pairing {Z : ℝ} (hz : 0 < Z) (J ψ : A) :
    ((Real.sqrt Z)⁻¹ • J) * (Real.sqrt Z • ψ) = J * ψ := by
  rw [smul_mul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hz).ne',one_smul]

theorem connection_scaling (I : A) (e : ℝ) (V : Slots A) (p : Jet A)
    {r : ℝ} (hr : r ≠ 0) (μ : Fin 4) :
    covariant I (r⁻¹ * e) (r • V) (scaleJet r p) μ = r • covariant I e V p μ := by
  simp only [covariant,scaleJet,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,smul_smul,smul_add]
  rw [show r⁻¹ * e * (r*r) = r * e by field_simp]

theorem ordered_scaling (I : A) (γ : Slots A) (e m : ℝ) (V : Slots A) (p : Jet A)
    {r : ℝ} (hr : r ≠ 0) :
    ordered I γ (r⁻¹ * e) m (r • V) (scaleJet r p) = (r*r) • ordered I γ e m V p := by
  unfold ordered
  simp only [connection_scaling I e V p hr,mul_smul_comm,←Finset.smul_sum]
  change r • p.row * (_ - m • r • p.col) = _
  rw [smul_comm m r,←smul_sub,smul_mul_smul]

theorem canonical_matter (I : A) (γ γs : Slots A) (e m : ℝ) (V : Slots A)
    (p ps : Jet A) {Z : ℝ} (hz : 0 < Z) :
    let r := Real.sqrt Z
    matter I γ γs (r⁻¹ * e) m (r • V) (scaleJet r p) (scaleJet r ps) =
      Z • matter I γ γs e m V p ps := by
  dsimp only
  have hr := (Real.sqrt_pos.mpr hz).ne'
  rw [matter,ordered_scaling _ _ _ _ _ _ hr,ordered_scaling _ _ _ _ _ _ hr,
    ←smul_add,Real.mul_self_sqrt hz.le,smul_comm,matter]

end UV.SectorPlane.Trial

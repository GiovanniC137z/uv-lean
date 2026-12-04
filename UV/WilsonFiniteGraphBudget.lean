import UV.WilsonFiniteGraphRouting
import UV.ContinueWilsonGraphCriterion

/-! Signed terms of a source graph after expansion of its interval numerators.
All parameter functions used by the hard-photon majorant are computed
from graph incidence, not supplied as estimates. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Matrix Set MeasureTheory UV.FurtherCurvatureShell
open scoped ENNReal ContDiff

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

abbrev Mark (n x : ℕ) := Fin n ⊕ (Fin n ⊕ Fin x)
abbrev OpenSlots {o : ℕ} (c : Fin o → ℕ) := (i : Fin o) × Fin (c i)

def owner : Mark n x → VisitSlot s r c
  | .inl a => G.incoming a
  | .inr (.inl a) => G.outgoing a
  | .inr (.inr a) => G.externalHop a

def labMode (p : Fin n → TorusMode) : Mark n x → TorusMode
  | .inl a => p a
  | .inr (.inl a) => -p a
  | .inr (.inr a) => G.externalMode a

def axial (p : Fin n → TorusMode) (a : Mark n x) : ℤ :=
  G.labMode p a (G.axis (G.owner a))

def sameAxis (j : Fin 4) := univ.filter (fun a : Mark n x => G.axis (G.owner a) = j)

def zeroPower (p : Fin n → TorusMode) (j : Fin 4) : Fin (Fintype.card (Mark n x) + 1) :=
  ⟨((G.sameAxis j).filter (fun a => G.axial p a = 0)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

def endFrequency (endChoice : Mark n x → Bool) (p : Fin n → TorusMode) (j : Fin 4) : ℤ :=
  ∑ a ∈ G.sameAxis j, wilsonMarkFrequency (G.axial p a) (G.direction (G.owner a)) (endChoice a)

def route (endChoice : Mark n x → Bool) : WilsonCharacterRouting n t (Fintype.card (OpenSlots c)) s r
    (fun _ => Fintype.card (Mark n x)) where
  incomingAxis i := G.axis (G.incoming i)
  outgoingAxis i := G.axis (G.outgoing i)
  incomingOrientation i := G.direction (G.incoming i)
  outgoingOrientation i := G.direction (G.outgoing i)
  incomingEndpoint i := endChoice (.inl i)
  outgoingEndpoint i := endChoice (.inr (.inl i))
  shortOrientation j a := G.direction (.inl ⟨j, a⟩)
  lengthPower := G.zeroPower
  axialOffset p k j := G.phaseAt p k (fun _ _ => 0) j + G.endFrequency endChoice p j
  firstShift p i := G.longShift p i 0
  secondShift p i := G.longShift p i 1
  furtherShift p i a := G.longShift p i a.succ.succ
  openMomentum p a :=
    let v := (Fintype.equivFin (OpenSlots c)).symm a
    G.openMode p v.1 v.2.castSucc
  admitted p _ _ := decide (G.Conserved p)

def edge (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (endChoice : Mark n x → Bool)
    (p : Fin n → TorusMode) (i : Fin n) : ℂ :=
  if p i = 0 then 0 else
    wilsonMarkCoefficient (G.axial p (.inl i)) (G.direction (G.incoming i)) (endChoice (.inl i)) *
    D (p i) (G.axis (G.incoming i)) (G.axis (G.outgoing i)) *
    wilsonMarkCoefficient (G.axial p (.inr (.inl i))) (G.direction (G.outgoing i)) (endChoice (.inr (.inl i)))

def lengthIntegral (u : ℝ → ℂ) (b : Fin 4 → ℕ) (endChoice : Mark n x → Bool)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (j : Fin 4) : ℂ :=
  wilsonLengthCharacter (fun h : ℝ => u h * (h : ℂ) ^ (G.zeroPower p j).val / (h : ℂ) ^ b j)
    (G.phaseAt p k l j + G.endFrequency endChoice p j)

/-- Actual complex weight of one endpoint choice. Its scalar prefactor
holds the fixed spin entries, external marks, free mass scale and the
combinatorial coefficient. No absolute values occur in the four common
history integrals. -/
def signedEndpoint (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (endChoice : Mark n x → Bool) (constant : ℂ) (p : Fin n → TorusMode)
    (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) : ℂ :=
  if G.Conserved p then constant * (∏ v : VisitSlot s r c, (wilsonChargedFactor (G.rowMode p k l v) : ℂ)) *
    (∏ j, G.lengthIntegral u b endChoice p k l j) * ∏ i, G.edge D endChoice p i
  else 0

theorem edge_norm (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (endChoice : Mark n x → Bool)
    (p : Fin n → TorusMode) (i : Fin n) :
    ‖G.edge D endChoice p i‖ₑ = wilsonPhotonCharacter D (p i) (G.axis (G.incoming i))
      (G.axis (G.outgoing i)) (G.direction (G.incoming i)) (G.direction (G.outgoing i))
      (endChoice (.inl i)) (endChoice (.inr (.inl i))) := by
  by_cases hp : p i = 0
  · simp only [edge, wilsonPhotonCharacter, if_pos hp, enorm_zero]
  · simp only [edge, wilsonPhotonCharacter, if_neg hp, axial, owner, labMode, Pi.neg_apply,
      ofReal_norm_eq_enorm]

theorem length_norm (u : ℝ → ℂ) (b : Fin 4 → ℕ) (endChoice : Mark n x → Bool)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (j : Fin 4) :
    ‖G.lengthIntegral u b endChoice p k l j‖ₑ =
      WilsonCharacterRouting.lengthWeight u (G.zeroPower p j) (b j)
        ((∑ a, if G.direction (.inl ⟨j,a⟩) then l j a j else -(l j a j)) +
          (G.route endChoice).axialOffset p k j) := by
  have sign (a : Fin (s j)) : wilsonHopSign (G.direction (.inl ⟨j,a⟩)) * l j a j =
      if G.direction (.inl ⟨j,a⟩) then l j a j else -(l j a j) := by
    cases h : G.direction (.inl ⟨j,a⟩) <;> simp [wilsonHopSign]
  simp only [lengthIntegral, G.phase_separates_short p k l, sign,
    WilsonCharacterRouting.lengthWeight, route, add_assoc, ofReal_norm_eq_enorm]

private theorem enorm_product {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∏ i, f i‖ₑ = ∏ i, ‖f i‖ₑ := by
  simp only [← ofReal_norm_eq_enorm, norm_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (f i)

private theorem charged_enorm (q : TorusMode) :
    ‖(wilsonChargedFactor q : ℂ)‖ₑ = ENNReal.ofReal (wilsonChargedFactor q) := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (wilson_charged_factor_range q).1]

private theorem row_product (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (ends : Mark n x → Bool) :
    (∏ v : VisitSlot s r c, ENNReal.ofReal (wilsonChargedFactor (G.rowMode p k l v))) =
      (∏ j, ∏ a, ENNReal.ofReal (wilsonChargedFactor (l j a))) *
      (∏ i, (G.route ends).longTrace p i (k i)) *
      ∏ a, ENNReal.ofReal (wilsonChargedFactor ((G.route ends).openMomentum p a)) := by
  let e := Fintype.equivFin (OpenSlots c)
  have op := e.symm.prod_comp (fun v : OpenSlots c =>
    ENNReal.ofReal (wilsonChargedFactor (G.openMode p v.1 v.2.castSucc)))
  have lt (i : Fin t) :
      (∏ a : Fin (r i + 2), ENNReal.ofReal (wilsonChargedFactor (k i + G.longShift p i a))) =
        (G.route ends).longTrace p i (k i) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [WilsonCharacterRouting.longTrace, route, ENNReal.ofReal_mul (wilson_charged_factor_range _).1.le,
      ENNReal.ofReal_prod_of_nonneg (fun a _ => (wilson_charged_factor_range _).1.le), mul_assoc]
    rfl
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  congr 1
  · rw [Fintype.prod_sigma, Fintype.prod_sigma]
    simp only [rowMode, lt]
  · exact op.symm

/-- Exact identification before summing any circulation. -/
theorem endpoint_norm (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (ends : Mark n x → Bool) (constant : ℂ) (p : Fin n → TorusMode)
    (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) :
    let R := G.route ends
    ‖G.signedEndpoint u b D ends constant p k l‖ₑ =
      ‖constant‖ₑ * (∏ i, R.longTrace p i (k i)) *
        ((if R.admitted p k l then ∏ i, ENNReal.ofReal (wilsonChargedFactor (R.openMomentum p i)) else 0) *
          ∏ j, R.shortTrace u b p k j (l j)) *
        ∏ i, wilsonPhotonCharacter D (p i) (R.incomingAxis i) (R.outgoingAxis i)
          (R.incomingOrientation i) (R.outgoingOrientation i) (R.incomingEndpoint i) (R.outgoingEndpoint i) := by
  intro R
  by_cases hc : G.Conserved p
  · have admitted : R.admitted p k l = true := by simp [R, route, hc]
    simp only [signedEndpoint, if_pos hc, admitted, if_true, enorm_mul, enorm_product,
      charged_enorm, G.row_product p k l ends, G.length_norm, G.edge_norm, WilsonCharacterRouting.shortTrace,
      Finset.prod_mul_distrib]
    dsimp only [R]
    ac_rfl
  · have admitted : R.admitted p k l = false := by simp [R, route, hc]
    simp [signedEndpoint, hc, admitted]

/-- The full joint sum of a complex endpoint term, with the absolute value
taken after the common history average. -/
theorem endpoint_sum (u : ℝ → ℂ) (b : Fin 4 → ℕ) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (ends : Mark n x → Bool) (constant : ℂ) :
    (∑' p, ∑' k, ∑' l, ‖G.signedEndpoint u b D ends constant p k l‖ₑ) =
      ‖constant‖ₑ * (G.route ends).absoluteSum u b D := by
  simp_rw [G.endpoint_norm]
  simp only [WilsonCharacterRouting.absoluteSum, WilsonCharacterRouting.chargedSum]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  simp_rw [mul_assoc (‖constant‖ₑ)]
  rw [ENNReal.tsum_mul_left, mul_assoc]

end UV.WilsonCharge.VisitGraph

import UV.WilsonWienerPreparation
import UV.ContinueWilsonChargedLoops

/-! Absolute summation of the complete matrix Fourier coefficients of closed
charged lines with at least two vertices, and of a single subtracted line.
The order of all four-spin matrices in each loop is retained. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped ENNReal Matrix.Norms.L2Operator

theorem ordered_word {n : ℕ} (F : Fin n → Symbol) (B : Fin n → ℝ) (H : ∀ i,Represents (B i) (F i)) :
    Represents (∏ i,B i) (fun x => (List.ofFn (fun i => F i x)).prod) := by
  induction n with
  | zero => simpa using represents_one
  | succ n ih =>
    rw [Fin.prod_univ_succ]; simp only [List.ofFn_succ,List.prod_cons]
    exact (H 0).product (ih (fun i => F i.succ) (fun i => B i.succ) (fun i => H i.succ))

def lineWord {n : ℕ} (S : Frequency → Symbol) (a : Fin n → Frequency) (V : Fin n → Frequency → Symbol)
    (k : Frequency) (x : LengthTorus) : DiracMatrix :=
  (List.ofFn (fun i => S (k+a i) x*V i k x)).prod

def coefficientMass (F : Symbol) : ℝ≥0∞ := ∑' z, ENNReal.ofReal ‖mFourierCoeff F z‖

theorem Represents.mass {C : ℝ} {F : Symbol} (h : Represents C F) : coefficientMass F ≤ ENNReal.ofReal C := by
  rw [coefficientMass,←ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h.coefficient_bound.1]
  exact ENNReal.ofReal_le_ofReal h.coefficient_bound.2

theorem charged_line_orders {m w C : ℝ} (hm : 0<m) (hw : 0≤w) (hc : 0≤C)
    {S : Frequency → Symbol} (hs : ∀ k, Represents (C/wilsonPrincipal m w k) (S k)) (n : ℕ)
    (a : Fin (n+2) → Frequency) (V : Fin (n+2) → Frequency → Symbol) (B : Fin (n+2) → ℝ)
    (hv : ∀ i k,Represents (B i) (V i k)) :
    (∑' k,coefficientMass (lineWord S a V k)) ≤
      ENNReal.ofReal ((C/(m+4*w))^(n+2) * ∏ i,B i) * (ENNReal.ofReal wilsonAxisSum)^4 := by
  let c := C/(m+4*w)
  let T := c^(n+2) * ∏ i,B i
  have b0 (i) : 0≤B i := (norm_nonneg _).trans ((hv i 0).bound 0)
  have t0 : 0≤T := mul_nonneg (pow_nonneg (div_nonneg hc (by positivity)) _) (prod_nonneg (fun i _ => b0 i))
  have cost (k : Frequency) : coefficientMass (lineWord S a V k) ≤
      ENNReal.ofReal T*ENNReal.ofReal (∏ i, wilsonChargedFactor (k+a i)) := by
    have word := ordered_word (fun i x => S (k+a i) x*V i k x) _ (fun i => (hs (k+a i)).product (hv i k))
    apply word.mass.trans_eq
    rw [←ENNReal.ofReal_mul t0]
    congr 1
    have eq (i) : C/wilsonPrincipal m w (k+a i)=c*wilsonChargedFactor (k+a i) := by
      simp only [wilsonPrincipal,c,wilsonChargedFactor,div_eq_mul_inv,mul_inv_rev,one_mul]; ring
    simp only [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,T]
    ring
  have scal : (∑' k,ENNReal.ofReal (∏ i, wilsonChargedFactor (k+a i))) ≤ (ENNReal.ofReal wilsonAxisSum)^4 := by
    convert wilson_charged_many_visit_bound (a 0) (a 1) (fun i : Fin n => a i.succ.succ) using 2
    funext k
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,show (0 : Fin (n+1)).succ = (1 : Fin (n+2)) by ext; simp]
    apply congrArg ENNReal.ofReal; ring
  apply (ENNReal.tsum_le_tsum cost).trans
  rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' scal _

theorem subtracted_line {m w C B : ℝ} (hc : 0≤C)
    {D : Frequency → Symbol} (hd : ∀ k,Represents (C/(wilsonPrincipal m w k)^2) (D k)) (a : Frequency)
    (V : Frequency → Symbol) (hv : ∀ k,Represents B (V k)) :
    (∑' k,coefficientMass (fun x => D (k+a) x*V k x)) ≤
      ENNReal.ofReal (C*B) * ENNReal.ofReal (∑' k, ((wilsonPrincipal m w k)⁻¹)^2) := by
  have b0 : 0≤B := (norm_nonneg _).trans ((hv 0).bound 0)
  have p0 : 0≤C*B := mul_nonneg hc b0
  let L := fun k => ((wilsonPrincipal m w k)⁻¹)^2
  have sc := WilsonCharge.principal_square_summable m w
  have bd (k) : coefficientMass (fun x => D (k+a) x*V k x) ≤ ENNReal.ofReal (C*B)*ENNReal.ofReal (L (k+a)) := by
    apply ((hd _).product (hv k)).mass.trans_eq
    rw [←ENNReal.ofReal_mul p0]; congr 1
    dsimp only [L]; ring
  apply (ENNReal.tsum_le_tsum bd).trans_eq
  have shift : (∑' i : Frequency,ENNReal.ofReal (L (i+a)))=∑' i,ENNReal.ofReal (L i) :=
    (Equiv.addRight a).tsum_eq (fun k => ENNReal.ofReal (L k))
  rw [ENNReal.tsum_mul_left,shift,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) sc]

end UV.WilsonWiener

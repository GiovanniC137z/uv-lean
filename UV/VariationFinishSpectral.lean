import UV.VariationFinishHeat
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
noncomputable section
open MeasureTheory Set Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
namespace UV.VariationFinish
open Real

def rate (M x : ℝ) := √(x+M^2)-M

def transfer (M r x : ℝ) := exp (-r * rate M x)

def dd (M r x y : ℝ) :=
  if x = y then deriv (transfer M r) x else (transfer M r x - transfer M r y)/(x-y)

def mixed (a b r : ℝ) :=
  ∫ v in (0:ℝ)..r, exp (-(r-v)*a)*exp (-v*b)

theorem transfer_derivative {x M : ℝ} (hx : 0 < x+M^2) (r : ℝ) :
    HasDerivAt (transfer M r) (transfer M r x * (-r/(2*√(x+M^2)))) x := by
  convert (((((hasDerivAt_id' x).add_const (M^2)).sqrt hx.ne').sub_const M).const_mul (-r)).exp using 1
  unfold transfer rate
  ring

theorem mixed_same (a r : ℝ) : mixed a a r = r * exp (-r*a) := by
  have hh (v : ℝ) : exp (-(r-v)*a)*exp (-v*a) = exp (-r*a) := by
    rw [←exp_add]; congr 1; ring
  simp only [mixed,hh,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem mixed_id (a b r : ℝ) :
    (a-b)*mixed a b r = exp (-r*b)-exp (-r*a) := by
  have h := UV.ThermalPair.Duhamel.mixed_heat_energy_integral a b r
  simp only [mul_assoc,intervalIntegral.integral_const_mul] at h
  exact h

/-- Coincident eigenvalues include the full degenerate eigenspace. The
scalar derivative is taken only where the square root is differentiable. -/
theorem dd_identity {x y M : ℝ} (hx : 0 ≤ x+M^2) (hy : 0 ≤ y+M^2)
    (hxy : x=y → 0 < x+M^2) (r : ℝ) :
    dd M r x y * (√(x+M^2)+√(y+M^2)) = -mixed (rate M x) (rate M y) r := by
  unfold dd
  split_ifs with he
  · subst y
    rw [(transfer_derivative (hxy rfl) r).deriv,mixed_same]
    have hp : 0 < √(x+M^2) := sqrt_pos.mpr (hxy rfl)
    unfold transfer
    rw [← two_mul]
    field_simp
  · have h := mixed_id (rate M x) (rate M y) r
    have hd : x-y = (rate M x-rate M y)*(√(x+M^2)+√(y+M^2)) := by
      unfold rate
      nlinarith [sq_sqrt hx,sq_sqrt hy]
    rw [div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr he)]
    unfold transfer
    rw [hd,← neg_sub,← h]
    ring

/-- The scalar entries after testing the Duhamel and Sylvester formulas
between any two eigenvectors on their common domain. -/
theorem discrete_entry {x y M : ℝ} (hx : 0 ≤ x+M^2) (hy : 0 ≤ y+M^2)
    (hxy : x=y → 0 < x+M^2) (r : ℝ) (dA dL : ℂ)
    (hs : (√(x+M^2) : ℂ)*dA + dA*(√(y+M^2) : ℂ) = dL) :
    -(∫ v in (0:ℝ)..r, (exp (-(r-v)*rate M x) : ℂ)*dA*(exp (-v*rate M y) : ℂ)) =
      (dd M r x y : ℂ)*dL := by
  have he (v : ℝ) :
      (exp (-(r-v)*rate M x) : ℂ)*dA*(exp (-v*rate M y) : ℂ) =
        ((exp (-(r-v)*rate M x)*exp (-v*rate M y) : ℝ):ℂ)*dA := by push_cast; ring
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal]
  have h := congrArg Complex.ofReal (dd_identity hx hy hxy r)
  push_cast at h
  change -((mixed (rate M x) (rate M y) r : ℂ)*dA) = _
  rw [← neg_mul,← h,← hs]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev MatrixC (ι : Type*) := Matrix ι ι ℂ

def diag (f : ι → ℝ) : MatrixC ι := diagonal fun i => (f i:ℂ)

theorem heat_diag (f : ι → ℝ) (r : ℝ) :
    heat (diag f) r = diag (fun i => exp (-r*f i)) := by
  rw [heat,diag,←diagonal_smul,Matrix.exp_diagonal]
  unfold diag
  congr 1
  ext i : 1
  rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_mul]

theorem entry_insertion (A B V : MatrixC ι) (r : ℝ) (i j : ι) :
    insertion A B V r i j = ∫ v in (0:ℝ)..r, (heat A (r-v) * V * heat B v) i j := by
  let L := (Matrix.entryLinearMap ℂ ℂ i j : MatrixC ι →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hc : Continuous (fun v => heat A (r-v) * V * heat B v) :=
    (((heat_time A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (heat_time B)
  exact (L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 r)).symm

def shift (M : ℝ) (X : MatrixC ι) := X - M • (1 : MatrixC ι)

/-- Boundaries of the square-root chart are allowed at either entry
separately. At a repeated zero the claimed derivative need not exist. -/
theorem divided_difference {x : ι → ℝ} {M : ℝ} (r : ℝ)
    {A L : ℝ → MatrixC ι} {V Q : MatrixC ι} {t : ℝ}
    (ha : HasDerivAt A V t) (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hd : A t = diag (fun i => √(x i+M^2))) (i j : ι)
    (hi : 0 ≤ x i+M^2) (hj : 0 ≤ x j+M^2) (hij : x i=x j → 0 < x i+M^2) :
    HasDerivAt (fun z => heat (shift M (A z)) r i j)
      ((dd M r (x i) (x j):ℂ)*Q i j) t := by
  have he : V * A t + A t * V = Q :=
    (ha.mul ha).unique ((hl.add_const _).congr_of_eventuallyEq hs)
  rw [hd] at he
  have hw : (√(x i+M^2) : ℂ)*V i j + V i j*(√(x j+M^2) : ℂ) = Q i j := by
    rw [←he,Matrix.add_apply,diag,mul_diagonal,diagonal_mul,add_comm]
  have eq : shift M (A t) = diag (fun i => rate M (x i)) := by
    rw [shift,hd,diag,← Matrix.diagonal_one,← diagonal_smul,diagonal_sub]
    simp [diag,rate,Complex.real_smul]
  let B := fun z => shift M (A z)
  have h := duhamel (show HasDerivAt B V t from ha.sub_const _) r
  let J := (Matrix.entryLinearMap ℝ ℂ i j : MatrixC ι →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hd' := J.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun z => heat (shift M (A z)) r i j)
    ((-insertion (shift M (A t)) (shift M (A t)) V r) i j) t at hd'
  rw [eq, Matrix.neg_apply,entry_insertion] at hd'
  simp only [heat_diag] at hd'
  simp only [diag,diagonal_mul,mul_diagonal] at hd'
  rw [← discrete_entry hi hj hij r _ _ hw]
  exact hd'

theorem divided_commutator (M r x y : ℝ) :
    dd M r x y * (x-y) = transfer M r x - transfer M r y := by
  unfold dd
  split_ifs with he
  · rw [he]; simp
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

/-- The graded convention enters only on the charge field. The transfer
is even. This is the eigenbasis identity, including repeated eigenvalues. -/
theorem spectral_brst (x : ι → ℝ) (M r : ℝ) (c dP : MatrixC ι)
    (χ : ι → ℂ)
    (hd : ∀ i j, dP i j = (dd M r (x i) (x j):ℂ)*(diag x*c-c*diag x) i j) :
    let P := diag (fun i => transfer M r (x i))
    dP = P*c-c*P ∧ dP *ᵥ χ + P *ᵥ (-(c *ᵥ χ)) = -(c *ᵥ (P *ᵥ χ)) := by
  intro P
  have hp : dP = P*c-c*P := by
    ext i j
    unfold P
    rw [hd,Matrix.sub_apply,Matrix.sub_apply,diag,diag,
      diagonal_mul,mul_diagonal,diagonal_mul,mul_diagonal]
    have h := congrArg Complex.ofReal (divided_commutator M r (x i) (x j))
    push_cast at h
    linear_combination c i j * h
  exact ⟨hp,by rw [hp, sub_mulVec,mulVec_neg,mulVec_mulVec,mulVec_mulVec]; abel⟩

end UV.VariationFinish

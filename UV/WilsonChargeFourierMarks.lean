import UV.WilsonChargeDetDerivative
import UV.WilsonChargeOperatorBound

/-! All charge marks of the full mode-mixing matrix in its joint
Fourier-spin Hilbert–Schmidt norm. -/
noncomputable section
namespace UV.WilsonCharge
open Filter MeasureTheory Matrix Finset Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace Topology ENNReal
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume

/-- Pair one outgoing charged momentum with the actual transfer. -/
private def transferEquiv : Slot×Slot ≃ (Fin 4×Fin 4)×(TorusMode×TorusMode) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.1.2-p.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.1-z.2.2))
  left_inv p := by simp
  right_inv p := by simp

private def legEntry (m w : ℝ) (j : Fin 4) (a : ℝ) (D : DiracMatrix) (f : WilsonTorusL2) (q : Slot×Slot) :=
  (wilsonPrincipal m w q.1.2:ℂ)⁻¹ * (hopElement q.1.2 q.2.2 j a f * D q.1.1 q.2.1)

private def spinCost (m w : ℝ) (D : DiracMatrix) :=
  (∑ b : Fin 4×Fin 4, ‖D b.1 b.2‖^2)*(∑' k : TorusMode,((wilsonPrincipal m w k)⁻¹)^2)

set_option maxHeartbeats 680000 in
private theorem leg_square (m w : ℝ) (j : Fin 4) (a : ℝ) (D : DiracMatrix) (f : WilsonTorusL2) :
    HasSum (fun q => ‖legEntry m w j a D f q‖^2) (spinCost m w D*‖f‖^2) := by
  let S (b : Fin 4×Fin 4) := ‖D b.1 b.2‖^2
  let P (k : TorusMode) := ((wilsonPrincipal m w k)⁻¹)^2
  let G (l : TorusMode) := ‖wilsonFourierBasis.repr f l‖^2
  have pSum : Summable P := principal_square_summable m w
  have gs : HasSum G (‖f‖^2) := by
    simpa [G] using lp.hasSum_norm (p:=2) (by norm_num) (wilsonFourierBasis.repr f)
  have sg := pSum.mul_of_nonneg gs.summable (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have pg := pSum.tsum_mul_tsum gs.summable sg
  let B := fun z : (Fin 4×Fin 4)×(TorusMode×TorusMode) => S z.1*(P z.2.1*G z.2.2)
  have sb : Summable B := (hasSum_fintype S).summable.mul_of_nonneg sg (fun _ => sq_nonneg _) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have bs : HasSum B (spinCost m w D*‖f‖^2) := by
    convert sb.hasSum using 1
    rw [←(hasSum_fintype S).summable.tsum_mul_tsum sg sb,←pg,gs.tsum_eq,tsum_fintype]
    exact mul_assoc _ _ _
  apply (transferEquiv.hasSum_iff.mpr bs).congr_fun
  intro q
  have phase : ‖Complex.exp ((((q.2.2 j : ℝ)*a:ℝ):ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp]
  simp only [B,S,P,G,Function.comp_apply,transferEquiv,Equiv.coe_fn_mk,legEntry,hopElement,
    norm_mul,phase,one_mul,norm_inv,←Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,
    inv_pow,mul_pow,sq_abs,wilsonFourierBasis.repr_apply_apply,wilson_basis_mode]
  ring

/-- The single signed hop as a bounded linear map into the same Fourier
matrix that enters the Fredholm determinant. -/
def fourierLeg (m w : ℝ) (j : Fin 4) (a : ℝ) (D : DiracMatrix) : WilsonTorusL2 →L[ℂ] HSKernel Slot :=
  let T : WilsonTorusL2→ₗ[ℂ]HSKernel Slot := {
    toFun := fun f => ⟨legEntry m w j a D f, memℓp_gen (by simpa using (leg_square m w j a D f).summable)⟩
    map_add' := fun f g => by
      ext q
      change legEntry m w j a D (f+g) q=legEntry m w j a D f q+legEntry m w j a D g q
      simp [legEntry,hopElement,inner_add_right]; ring
    map_smul' := fun c f => by
      ext q
      change legEntry m w j a D (c • f) q=c*legEntry m w j a D f q
      simp [legEntry,hopElement,inner_smul_right]; ring }
  T.mkContinuous (√(spinCost m w D)) (fun f => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,sq_sqrt (by unfold spinCost; positivity)]
    have eq := (lp.hasSum_norm (p:=2) (by norm_num) (T f)).unique
      (by simpa using leg_square m w j a D f)
    simpa using eq.le)

def physicalMarkHS (m w : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→WilsonTorusL2) : HSKernel Slot :=
  ∑ j, (fourierLeg m w j (h j) (wilsonVisitSpin j 1 (h j) w) (F j true) +
    fourierLeg m w j (-(h j)) (wilsonVisitSpin j (-1) (h j) w) (F j false))

theorem full_mark_entry (m w : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→WilsonTorusL2) (i j : Slot) :
    matrixEntry (physicalMarkHS m w h F) i j = markedSection id m w h F i j := by
  simp only [matrixEntry,physicalMarkHS,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_add,Pi.add_apply,
    markedSection,id_eq,Finset.mul_sum,mul_add]
  rfl

theorem full_charge_marks (m w : ℝ) (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ}
    (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun y => |X j b y|^n) 2 M) :
    let A := fun n e => physicalMarkHS m w h (fun j b => phaseLp (meas j b) (mom j b) n e)
    (∀ n e,HasDerivAt (A n) (A (n+1) e) e) ∧ ContDiff ℝ (⊤:ℕ∞) (A 0) ∧
      ∀ n : ℕ,iteratedDeriv n (A 0)=A n := by
  intro A
  have der (n : ℕ) (e : ℝ) : HasDerivAt (A n) (A (n+1) e) e := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.add
    · exact ((fourierLeg m w j (h j) _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e (charge_derivative (meas j true) (mom j true) n e)
    · exact ((fourierLeg m w j (-(h j)) _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e (charge_derivative (meas j false) (mom j false) n e)
  have marks (n : ℕ) : iteratedDeriv n (A 0)=A n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun e => (der n e).deriv
  refine ⟨der,contDiff_iff_iteratedDeriv.mpr ⟨?_,?_⟩,marks⟩
  · intro n _; rw [marks]; exact continuous_iff_continuousAt.mpr fun e => (der n e).continuousAt
  · intro n _; rw [marks]; exact fun e => (der n e).differentiableAt

/-- A single leg constant is uniform over the eight signed directions
and the full compact support of the common length law. -/
theorem uniform_fourier_leg (m w : ℝ) : ∃ C : ℝ, 0≤C ∧
    ∀ (j : Fin 4) (b : Bool) (l : ℝ), l∈Set.Icc (1:ℝ) 2 → ∀ (a : ℝ) (f : WilsonTorusL2),
      ‖fourierLeg m w j a (wilsonVisitSpin j (if b then 1 else -1) l w) f‖≤C*‖f‖ := by
  let cost := fun (p : Fin 4×Bool) (l : ℝ) =>
    √(spinCost m w (wilsonVisitSpin p.1 (if p.2 then 1 else -1) l w))
  have compact (p : Fin 4×Bool) : ∃ C : ℝ, 0≤C ∧ ∀ l∈Set.Icc (1:ℝ) 2,cost p l≤C := by
    have cont : ContinuousOn (cost p) (Set.Icc (1:ℝ) 2) := by
      intro l hl
      have nz : (2:ℝ)*l≠0 := by nlinarith only [hl.1]
      apply ContinuousAt.continuousWithinAt
      simp only [cost,spinCost,wilsonVisitSpin,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop (disch := assumption)
    obtain ⟨C,bound⟩ := isCompact_Icc.bddAbove_image cont
    exact ⟨max 0 C,le_max_left ..,fun l hl => (bound (Set.mem_image_of_mem _ hl)).trans (le_max_right ..)⟩
  choose c pos hc using compact
  refine ⟨∑ p,c p,sum_nonneg (fun p _ => pos p),?_⟩
  intro j b l hl a f
  let D := wilsonVisitSpin j (if b then 1 else -1) l w
  have step : ‖fourierLeg m w j a D f‖≤cost (j,b) l*‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖fourierLeg m w j a D f‖^2 ≤ (√(spinCost m w D)*‖f‖)^2
    rw [mul_pow,sq_sqrt (by unfold spinCost; positivity)]
    have eq := (lp.hasSum_norm (p:=2) (by norm_num) (fourierLeg m w j a D f)).unique
      (by simpa using leg_square m w j a D f)
    simpa using eq.le
  exact step.trans (mul_le_mul_of_nonneg_right
    ((hc (j,b) l hl).trans (single_le_sum (fun p _ => pos p) (mem_univ (j,b)))) (norm_nonneg _))

end UV.WilsonCharge

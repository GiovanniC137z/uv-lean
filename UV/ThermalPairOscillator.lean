import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! One normalized boson mode on finite occupation vectors. The coefficient
space can carry all spectator photons and matter variables. -/
noncomputable section
namespace UV.ThermalPair.Oscillator
open scoped ComplexInnerProductSpace ENNReal

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

abbrev Core (M : Type*) [Zero M] := ℕ →₀ M

/-- Real occupation coefficient of a ladder step, as a complex scalar. -/
def rootN (n : ℕ) : ℂ := (Real.sqrt n : ℝ)

private theorem rootN_sq (n : ℕ) : rootN n*rootN n = (n : ℂ) := by
  unfold rootN
  exact_mod_cast Real.mul_self_sqrt (n.cast_nonneg (α := ℝ))

/-- Annihilation on finite support, in the occupation basis. -/
def lower : Core M →ₗ[ℂ] Core M where
  toFun v := Finsupp.ofSupportFinite (fun n => rootN (n+1) • v (n+1)) (by
    apply (v.finite_support.preimage Nat.succ_injective.injOn).subset
    intro n hn hzero
    exact hn (by simp [show v (n+1)=0 from hzero]))
  map_add' v w := by ext n; exact smul_add _ _ _
  map_smul' a v := by ext n; exact smul_comm _ a _

private def raised (v : Core M) : ℕ → M
  | 0 => 0
  | n+1 => rootN (n+1) • v n

/-- Creation on the same core. Its vacuum output coefficient is zero. -/
def raise : Core M →ₗ[ℂ] Core M where
  toFun v := Finsupp.ofSupportFinite (raised v) (by
    apply (v.finite_support.image Nat.succ).subset
    rintro (_|n) hn
    · exact (hn rfl).elim
    · refine ⟨n,?_,rfl⟩
      intro hz
      exact hn (by simp [raised, show v n=0 from hz]))
  map_add' v w := by ext (_|n); exact (zero_add _).symm; exact smul_add _ _ _
  map_smul' a v := by ext (_|n); exact (smul_zero _).symm; exact smul_comm _ a _

@[simp] theorem lower_apply (v : Core M) (n : ℕ) :
    (lower v) n=rootN (n+1) • v (n+1) := rfl

@[simp] theorem raise_zero (v : Core M) : (raise v) 0=0 := rfl

@[simp] theorem raise_succ (v : Core M) (n : ℕ) :
    (raise v) (n+1)=rootN (n+1) • v n := rfl

/-- The boundary contribution at occupation zero gives the same CCR as
at every positive occupation. -/
theorem ladder_commutator (v : Core M) : lower (raise v)-raise (lower v)=v := by
  ext n
  cases n with
  | zero => simp [rootN]
  | succ n =>
    simp only [Finsupp.sub_apply,lower_apply,raise_succ,smul_smul,rootN_sq,
      Nat.cast_succ, ←sub_smul]
    module

/-- Position of the oscillator with frequency k, in units ℏ=1. -/
def position (k : ℝ) : Core M →ₗ[ℂ] Core M :=
  ((Real.sqrt (2*k):ℂ)⁻¹) • (raise+lower)

/-- Canonical momentum of the same oscillator. -/
def momentum (k : ℝ) : Core M →ₗ[ℂ] Core M :=
  (Complex.I*(k:ℂ)*(Real.sqrt (2*k):ℂ)⁻¹) • (raise-lower)

private theorem norm_scalar {k : ℝ} (hk : 0<k) :
    (Real.sqrt (2*k):ℂ)*(Real.sqrt (2*k):ℂ)=2*(k:ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (mul_pos (by norm_num) hk).le

/-- The position/momentum commutator is exactly i times the identity on
the full algebraic occupation core. -/
theorem canonical_commutator {k : ℝ} (hk : 0<k) (v : Core M) :
    position k (momentum k v)-momentum k (position k v)=Complex.I • v := by
  let α := (Real.sqrt (2*k):ℂ)⁻¹
  let β := Complex.I*(k:ℂ)*α
  have raw : ((raise+lower) : Core M →ₗ[ℂ] Core M) (raise v-lower v)-
      ((raise-lower) : Core M →ₗ[ℂ] Core M) (raise v+lower v) = (2:ℂ) • v := by
    calc
      _ = (2:ℂ) • (lower (raise v)-raise (lower v)) := by
        simp only [LinearMap.add_apply,LinearMap.sub_apply,map_sub,map_add]
        module
      _ = _ := by rw [ladder_commutator]
  have coeff : α*β*2=Complex.I := by
    have hq : (Real.sqrt (2*k):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<2*k)).ne'
    dsimp [α,β]
    field_simp
    linear_combination -(norm_scalar hk)
  change α • (((raise+lower) : Core M →ₗ[ℂ] Core M) (β • (raise v-lower v)))-
    β • (((raise-lower) : Core M →ₗ[ℂ] Core M) (α • (raise v+lower v))) = _
  rw [map_smul,map_smul,smul_smul,smul_smul,mul_comm β α,←smul_sub,raw,smul_smul,coeff]

/-- Finite occupation vectors in the physical Hilbert norm. -/
def toHilbert : Core M →ₗ[ℂ] lp (fun _ : ℕ => M) 2 where
  toFun v := ⟨(fun n => v n),(memℓp_zero v.finite_support).of_exponent_ge (by norm_num)⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl

theorem norm_sq_occupation (v : Core M) :
    ‖toHilbert v‖^2=∑' n, ‖v n‖^2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2:ℝ≥0∞)) (by norm_num) (toHilbert v)
  exact_mod_cast h

omit [InnerProductSpace ℂ M] in
private theorem weighted_summable (v : Core M) (f : ℕ → ℝ) :
    Summable (fun n => f n*‖v n‖^2) :=
  summable_of_ne_finset_zero (s := v.support) fun n hn => by
    simp [Finsupp.notMem_support_iff.mp hn]

/-- The bare single-mode energy counts k per occupied quantum. -/
def occupationEnergy (k : ℝ) (v : Core M) := ∑' n : ℕ, (k*n)*‖v n‖^2

private theorem root_norm_sq (n : ℕ) (v : M) : ‖rootN n • v‖^2=(n:ℝ)*‖v‖^2 := by
  simp only [norm_smul,mul_pow,rootN,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (n.cast_nonneg (α := ℝ))]

/-- Annihilation counts the actual occupied quanta in the input vector. -/
theorem lower_norm_sq (v : Core M) : ‖toHilbert (lower v)‖^2=occupationEnergy 1 v := by
  rw [norm_sq_occupation,occupationEnergy,(weighted_summable v (fun n : ℕ => 1*n)).tsum_eq_zero_add]
  simp [root_norm_sq]

/-- Creation contributes one further quantum including at occupation zero. -/
theorem raise_norm_sq (v : Core M) :
    ‖toHilbert (raise v)‖^2=occupationEnergy 1 v+‖toHilbert v‖^2 := by
  have hsum (w : Core M) : Summable (fun n => ‖w n‖^2) := by
    simpa using weighted_summable w (fun _ => 1)
  rw [norm_sq_occupation,(hsum (raise v)).tsum_eq_zero_add,raise_zero,norm_zero,
    zero_pow (by decide : 2≠0),zero_add,norm_sq_occupation,occupationEnergy,
    ←(weighted_summable v (fun n : ℕ => 1*n)).tsum_add (hsum v)]
  apply tsum_congr
  intro n
  simp only [raise_succ,root_norm_sq,Nat.cast_add,Nat.cast_one,one_mul]
  ring

/-- Exact graph-form identity. The k times norm-square term is the
zero-point contribution when the bare energy counts particles from zero. -/
theorem oscillator_energy_identity {k : ℝ} (hk : 0<k) (v : Core M) :
    k^2*‖toHilbert (position k v)‖^2+‖toHilbert (momentum k v)‖^2 =
      2*occupationEnergy k v+k*‖toHilbert v‖^2 := by
  have hroot := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) hk)
  have coef : (k*(Real.sqrt (2*k))⁻¹)^2=k/2 := by
    field_simp
    rw [Real.sq_sqrt (by positivity : 0≤k*2)]
  have energy : occupationEnergy k v=k*occupationEnergy 1 v := by
    unfold occupationEnergy
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  let c := toHilbert (raise v)
  let a := toHilbert (lower v)
  have pair : ‖c+a‖^2+‖c-a‖^2=2*(‖c‖^2+‖a‖^2) := by
    simpa only [sq] using parallelogram_law_with_norm ℂ c a
  calc
    _ = (k/2)*(‖c+a‖^2+‖c-a‖^2) := by
      dsimp only [c,a]
      simp only [position,momentum,LinearMap.smul_apply,LinearMap.add_apply,
        LinearMap.sub_apply,map_smul,map_add,map_sub,norm_smul,norm_inv,norm_mul,
        Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hk.le, abs_of_nonneg hroot.le]
      rw [←coef]
      ring
    _ = _ := by
      rw [pair,energy]
      dsimp only [c,a]
      rw [raise_norm_sq,lower_norm_sq]
      ring

/-- Each graph norm is controlled by twice the bare occupation energy,
together with the vacuum contribution. -/
theorem oscillator_graph_bounds {k : ℝ} (hk : 0<k) (v : Core M) :
    let B := 2*occupationEnergy k v+k*‖toHilbert v‖^2
    k^2*‖toHilbert (position k v)‖^2≤B ∧ ‖toHilbert (momentum k v)‖^2≤B := by
  intro B
  dsimp only [B]
  rw [←oscillator_energy_identity hk]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (by positivity)⟩

/-- An operation on the matter and remaining modes acts coefficientwise. -/
def spectator (T : M →ₗ[ℂ] M) : Core M →ₗ[ℂ] Core M := Finsupp.mapRange.linearMap T

/-- Spectator operations commute with both canonical operators. -/
theorem spectator_commutes (T : M →ₗ[ℂ] M) (k : ℝ) :
    Commute (spectator T) (position k) ∧ Commute (spectator T) (momentum k) := by
  have low (v : Core M) : spectator T (lower v)=lower (spectator T v) := by
    ext n
    exact T.map_smul _ _
  have high (v : Core M) : spectator T (raise v)=raise (spectator T v) := by
    ext n
    cases n with
    | zero => exact T.map_zero
    | succ n => exact T.map_smul _ _
  constructor <;> apply LinearMap.ext <;> intro v
  · simp only [Module.End.mul_apply,position,LinearMap.smul_apply,LinearMap.add_apply,
      map_smul,map_add,low,high]
  · simp only [Module.End.mul_apply,momentum,LinearMap.smul_apply,LinearMap.sub_apply,
      map_smul,map_sub,low,high]

/-- The ladder operators are mutual adjoints as forms on the occupation
core, with the ℓ² Hilbert pairing and arbitrary spectator states. -/
theorem ladder_adjoint (u v : Core M) :
    ⟪toHilbert (raise u),toHilbert v⟫=⟪toHilbert u,toHilbert (lower v)⟫ := by
  have hs := lp.summable_inner (𝕜 := ℂ) (toHilbert (raise u)) (toHilbert v)
  rw [lp.inner_eq_tsum,hs.tsum_eq_zero_add,lp.inner_eq_tsum]
  change ⟪(raise u) 0,v 0⟫+(∑' n : ℕ, ⟪(raise u) (n+1),v (n+1)⟫)=
    ∑' n : ℕ, ⟪u n,(lower v) n⟫
  simp only [raise_zero,inner_zero_left,zero_add,raise_succ,lower_apply,inner_smul_left,
    inner_smul_right,rootN,Complex.conj_ofReal]

/-- Both physical oscillator coordinates are symmetric on this core. -/
theorem canonical_forms_symmetric (k : ℝ) (u v : Core M) :
    ⟪toHilbert (position k u),toHilbert v⟫=⟪toHilbert u,toHilbert (position k v)⟫ ∧
    ⟪toHilbert (momentum k u),toHilbert v⟫=⟪toHilbert u,toHilbert (momentum k v)⟫ := by
  have low : ⟪toHilbert (lower u),toHilbert v⟫=⟪toHilbert u,toHilbert (raise v)⟫ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (ladder_adjoint v u).symm
  simp only [position,momentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,map_add,map_sub,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,map_inv₀,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ladder_adjoint,low]
  constructor <;> ring

end UV.ThermalPair.Oscillator

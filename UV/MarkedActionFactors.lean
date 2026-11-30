import UV.MarkedRootHessian
import UV.ContinueNetworkOrdered
import UV.ContinueCompressedModesMaxwell
import UV.ContinueOSPositiveWick
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Ordered marked heat words in the two root Hessians. Each Fourier probe
changes the circulating momentum on the full lattice. The contact sums over
ordered pairs of probes, hence uses half the polarized contact. -/
noncomputable section

open Real UV.SectorPlane Polynomial
open scoped RealInnerProductSpace
namespace UV.MarkedRoot.OrderedAction

variable {b : NormalReciprocalBasis} {ι : Type*} [Fintype ι]

structure Probes (b : NormalReciprocalBasis) (ι : Type*) where
  mode : ι → NormalReciprocalLattice b
  axis : ι → UnitVector OSFourSpace
  amplitude : ι → ℝ

abbrev Slot := Option (Fin 4)
abbrev Line (b : NormalReciprocalBasis) := NormalReciprocalLattice b × Slot

/-- The signed root and harmonic boundary readout are applied to each probe. -/
def coupling (A : Probes b ι) (r sign : ℝ) (h : ι) :=
  sign * A.amplitude h * exp (-r*‖(A.mode h : OSFourSpace)‖)

def covD (A : Probes b ι) (a : OSFourSpace) (c : ι → ℝ) (j : Fin 4)
    (f : NormalReciprocalLattice b → ℝ) (k : NormalReciprocalLattice b) :=
  ((k:OSFourSpace) j+a j)*f k + ∑ h, c h*(A.axis h).val j*f (k-A.mode h)

/-- Sum of the kinetic square over an arbitrary finite number of simultaneous
plane waves. The ordered pair sum automatically includes the diagonal contacts. -/
theorem covD_square (A : Probes b ι) (a : OSFourSpace) (c : ι → ℝ)
    (f : NormalReciprocalLattice b → ℝ) (k : NormalReciprocalLattice b) :
    (∑ j,covD A a c j (covD A a c j f) k) =
      ‖(k:OSFourSpace)+a‖^2*f k +
      (∑ h,c h*⟪(k:OSFourSpace)+a+((k:OSFourSpace)+a)-(A.mode h:OSFourSpace),(A.axis h).val⟫*
        f (k-A.mode h)) +
      ∑ h,∑ g,c h*c g*⟪(A.axis h).val,(A.axis g).val⟫*f (k-A.mode h-A.mode g) := by
  simp only [covD,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.inner_apply,
    RCLike.inner_apply,conj_trivial,PiLp.sub_apply,PiLp.add_apply,Submodule.coe_sub,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
  conv_rhs => arg 2; enter [2,h]; rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro h _
    simp only [← add_assoc]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intros
      ring

abbrev Label (ι : Type*) := Sum ι (ι × ι)

def degree : Label ι → ℕ
  | .inl _ => 1
  | .inr _ => 2

def transfer (A : Probes b ι) : Label ι → NormalReciprocalLattice b
  | .inl h => A.mode h
  | .inr (h,g) => A.mode h + A.mode g

def next (A : Probes b ι) (x : Line b) (l : Label ι) (j : Slot) : Line b :=
  (x.1 - transfer A l, j)

/-- The interaction symbol from the charged Hessian. The spin term is
absent on the scalar ghost. There is one minus sign per heat insertion. -/
def vertex (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (x : Line b) (j : Slot) : Label ι → ℝ
  | .inl h => -coupling A r sign h * linearEntry vector x.2 j
      ((x.1:OSFourSpace)+a-(A.mode h:OSFourSpace)) (A.mode h) (A.axis h)
  | .inr (h,g) => -(coupling A r sign h * coupling A r sign g) *
      (contactEntry x.2 j (A.axis h) (A.axis g)/2)

def heat (a : OSFourSpace) (s : ℝ) (x : Line b) := exp (-s*‖(x.1:OSFourSpace)+a‖^2)

/-- A polynomial for an ordered heat word, acting on arbitrary Fourier data.
The final free heat interval acts on the supplied data before any vertex. -/
def heatWord (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) : List ℝ → Line b → ℝ[X]
  | [], x => C (heat a last x*f x)
  | s :: ss, x => ∑ l : Label ι, ∑ j : Slot,
      C (heat a s x*vertex A a r sign vector x j l) *
        (X^(degree l)*heatWord A a r sign vector last f ss (next A x l j))

/-- Route recursion at a fixed source order. Two powers are spent for a
contact, one for a linear mark. The unperturbed word has degree zero. -/
def routed (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) : List ℝ → Line b → ℕ → ℝ
  | [], x, n => if n=0 then heat a last x*f x else 0
  | s :: ss, x, n => ∑ l : Label ι, ∑ j : Slot,
      heat a s x*vertex A a r sign vector x j l *
        (if degree l ≤ n then routed A a r sign vector last f ss (next A x l j) (n-degree l) else 0)

theorem heatWord_coeff (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) (ss : List ℝ) (x : Line b) (n : ℕ) :
    (heatWord A a r sign vector last f ss x).coeff n = routed A a r sign vector last f ss x n := by
  induction ss generalizing x n with
  | nil => simp [heatWord,routed,coeff_C]
  | cons s ss ih => simp only [heatWord,routed,finset_sum_coeff,coeff_C_mul,coeff_X_pow_mul',ih]

/-- Carrier Hessian with the zero-field term subtracted. The kinetic part
is defined by differentiating twice with the same covariant derivative. -/
def perturbation (A : Probes b ι) (a : OSFourSpace) (r sign z : ℝ) (vector : Bool)
    (f : Line b → ℝ) (x : Line b) :=
  let c := fun h => z*coupling A r sign h
  (∑ j,covD A a c j (covD A a c j (fun k => f (k,x.2))) x.1) -
    ‖(x.1:OSFourSpace)+a‖^2*f x +
    ∑ h,∑ j : Slot,c h*(if vector then spinEntry (A.mode h) (A.axis h) x.2 j else 0)*
      f (x.1 - A.mode h,j)

theorem signed_vertex_sum (A : Probes b ι) (a : OSFourSpace) (r sign z : ℝ)
    (vector : Bool) (f : Line b → ℝ) (x : Line b) :
    (∑ l : Label ι,∑ j : Slot, z^degree l * vertex A a r sign vector x j l * f (next A x l j)) =
      -perturbation A a r sign z vector f x := by
  classical
  let c := coupling A r sign
  let k := x.1
  let u := x.2
  have lt (h : ι) :
      (∑ j : Slot, z^degree (.inl h : Label ι) * vertex A a r sign vector x j (.inl h) *
        f (next A x (.inl h) j)) =
      -(z*c h*⟪(k:OSFourSpace)+a+((k:OSFourSpace)+a)-(A.mode h:OSFourSpace),(A.axis h).val⟫*
        f (k-A.mode h,u)) -
      ∑ j : Slot, z*c h*(if vector then spinEntry (A.mode h) (A.axis h) u j else 0)*f (k-A.mode h,j) := by
    let D := ⟪(k:OSFourSpace)+a+((k:OSFourSpace)+a)-(A.mode h:OSFourSpace),(A.axis h).val⟫
    have ha : (k:OSFourSpace)+a-(A.mode h:OSFourSpace)+((k:OSFourSpace)+a-(A.mode h:OSFourSpace))+
        (A.mode h:OSFourSpace) = (k:OSFourSpace)+a+((k:OSFourSpace)+a)-(A.mode h:OSFourSpace) := by abel
    let g := fun j : Slot => z*c h*(if vector then spinEntry (A.mode h) (A.axis h) u j else 0)*f (k-A.mode h,j)
    calc _ = ∑ j : Slot, ((if u=j then -(z*c h*D*f (k-A.mode h,j)) else 0) - g j) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  dsimp [D,k,u,c,g,degree,vertex,next,transfer,linearEntry,ha]
                  rw [show (x.1:OSFourSpace)+a-(A.mode h:OSFourSpace)+((x.1:OSFourSpace)+a-(A.mode h:OSFourSpace))+
                      (A.mode h:OSFourSpace) = (x.1:OSFourSpace)+a+((x.1:OSFourSpace)+a)-(A.mode h:OSFourSpace) by abel]
                  split <;> ring
         _ = _ := by rw [Finset.sum_sub_distrib];simp [D,g]
  have qt (h g : ι) :
      (∑ j : Slot, z^degree (.inr (h,g) : Label ι) * vertex A a r sign vector x j (.inr (h,g)) *
        f (next A x (.inr (h,g)) j)) =
      -((z*c h)*(z*c g)*⟪(A.axis h).val,(A.axis g).val⟫*f (k-A.mode h-A.mode g,u)) := by
    calc _ = ∑ j : Slot, if u=j then
              -((z*c h)*(z*c g)*⟪(A.axis h).val,(A.axis g).val⟫*f (k-A.mode h-A.mode g,j)) else 0 := by
                apply Finset.sum_congr rfl
                intro j _
                dsimp [u,k,degree,vertex,contactEntry,next,transfer,c]
                rw [←sub_sub]
                split <;> ring
         _ = _ := by simp
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [lt,qt]
  simp only [perturbation,covD_square,Finset.sum_sub_distrib,Finset.sum_neg_distrib,k,c,u]
  ring

/-- Alternating free heat and the negative perturbation itself. The time
arguments are successive (possibly zero) ordered simplex intervals. -/
def orderedEvolution (A : Probes b ι) (a : OSFourSpace) (r sign z : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) : List ℝ → Line b → ℝ
  | [], x => heat a last x*f x
  | s::ss, x => -heat a s x*perturbation A a r sign z vector
       (orderedEvolution A a r sign z vector last f ss) x

theorem heatWord_eval (A : Probes b ι) (a : OSFourSpace) (r sign z : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) (ss : List ℝ) (x : Line b) :
    (heatWord A a r sign vector last f ss x).eval z = orderedEvolution A a r sign z vector last f ss x := by
  induction ss generalizing x with
  | nil => simp [heatWord,orderedEvolution]
  | cons s ss ih =>
    simp only [heatWord,eval_finset_sum,eval_mul,eval_C,eval_X_pow,ih,orderedEvolution]
    rw [neg_mul,←mul_neg,←signed_vertex_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

/-- Close a single Fourier word on the same mode and component at both ends. -/
def diagonalData (y x : Line b) : ℝ := if x=y then 1 else 0

/-- Both roots in the marked curvature trace. Five vector components carry
weight 1/2 and one scalar ghost carries weight -1 for each sign. -/
def statistics {R : Type*} [AddCommGroup R] [Module ℝ R]
    (F : ℝ → Bool → Slot → R) : R :=
  let root := fun sign : ℝ => (1/2:ℝ) • (∑ j : Slot, F sign true j) - F sign false none
  root 1 + root (-1)

def closedJet (A : Probes b ι) (a : OSFourSpace) (r last : ℝ) (ss : List ℝ)
    (k : NormalReciprocalLattice b) : ℝ[X] :=
  statistics fun sign vector j => heatWord A (sign • a) r sign vector last (diagonalData (k,j)) ss (k,j)

/-- At fixed time intervals and unrestricted circulating mode, all electric
orders of the two-root weighted trace have the signed route expansion. -/
theorem closedJet_coeff (A : Probes b ι) (a : OSFourSpace) (r last : ℝ) (ss : List ℝ)
    (k : NormalReciprocalLattice b) (n : ℕ) :
    (closedJet A a r last ss k).coeff n = statistics (fun sign vector j =>
      routed A (sign • a) r sign vector last (diagonalData (k,j)) ss (k,j) n) := by
  simp only [closedJet,statistics,coeff_add,coeff_sub,coeff_smul,finset_sum_coeff,heatWord_coeff]

theorem closedJet_eval (A : Probes b ι) (a : OSFourSpace) (r last z : ℝ) (ss : List ℝ)
    (k : NormalReciprocalLattice b) :
    (closedJet A a r last ss k).eval z = statistics (fun sign vector j =>
      orderedEvolution A (sign • a) r sign z vector last (diagonalData (k,j)) ss (k,j)) := by
  simp only [closedJet,statistics,eval_add,eval_sub,eval_smul,eval_finset_sum,heatWord_eval,smul_eq_mul]

/-- Each root has statistical multiplicity 3/2 in the unperturbed trace.
The two holonomy shifts are kept distinct at fixed momentum. -/
theorem unperturbed_multiplicity (A : Probes b ι) (a : OSFourSpace) (r t : ℝ)
    (k : NormalReciprocalLattice b) :
    (closedJet A a r t [] k).coeff 0 =
      (3/2:ℝ)*(exp (-t*‖(k:OSFourSpace)+a‖^2) + exp (-t*‖(k:OSFourSpace)-a‖^2)) := by
  rw [closedJet_coeff]
  simp [statistics,routed,diagonalData,heat,sub_eq_add_neg]
  ring

/-- Only source orders between the number of insertions and twice that
number can contribute. This makes the ordered Duhamel expansion finite
at each electromagnetic order. -/
theorem routed_degree_range (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) (ss : List ℝ) (x : Line b) (n : ℕ)
    (hout : n < ss.length ∨ 2*ss.length < n) :
    routed A a r sign vector last f ss x n = 0 := by
  induction ss generalizing x n with
  | nil => simp [routed,show n≠0 by simp only [List.length_nil] at hout; omega]
  | cons s ss ih =>
    simp only [routed]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · have hd : 1 ≤ degree l ∧ degree l ≤ 2 := by cases l <;> simp [degree]
      rw [ih _ _ (by simp only [List.length_cons] at hout;omega),mul_zero]
    · exact mul_zero _

/-- Formal exponential of the connected heat insertions, after the zero-field
weight has been extracted. Each ordered collection of k loops has factor
1/k! and the electric orders of its members add to n. -/
theorem loop_collection_coeff (W : PowerSeries ℝ) (hW : PowerSeries.constantCoeff W = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst W) =
      ∑ k ∈ Finset.range (n+1), (k.factorial:ℝ)⁻¹ *
        ∑ l ∈ Finset.finsuppAntidiag (Finset.range k) n,
            ∏ i ∈ Finset.range k, PowerSeries.coeff (l i) W := by
  classical
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hW
  rw [PowerSeries.coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [PowerSeries.coeff_exp,PowerSeries.coeff_pow,smul_eq_mul]
    norm_num
  · intro k hk
    change k ∈ Finset.range (n+1)
    by_contra hn
    have hl : n<k := by simpa using hn
    obtain ⟨U,hU⟩ := PowerSeries.X_dvd_iff.mpr hW
    have hpow : PowerSeries.coeff n (W^k)=0 := by
      rw [hU,mul_pow,PowerSeries.coeff_X_pow_mul',if_neg (Nat.not_le_of_lt hl)]
    exact hk (by dsimp only; rw [hpow,smul_zero])

open MeasureTheory Set
open scoped ENNReal

/-- Lebesgue mass of the entire ordered chamber for n marked vertices.
Coincident and endpoint insertion times are Lebesgue-null. -/
theorem ordered_volume (n : ℕ) : volume (directionalOrderedSet n) = ((n.factorial:ℝ≥0∞))⁻¹ := by
  have h := directionalOrderedCost_eq_prefix_product (fun _ : Fin n => (1:ℝ))
  have hc : directionalOrderedCost (fun _ : Fin n => (1:ℝ)) = volume (directionalOrderedSet n) := by
    simp [directionalOrderedCost,directionalOrderedDensity]
  have hprefix (j : Fin n) : directionalOrderedPrefix (fun _ : Fin n => (1:ℝ)) j = (j.val:ℝ)+1 := by
    rw [directionalOrderedPrefix, ← Finset.sum_filter]
    rw [show (Finset.univ.filter (fun i : Fin n => i ≤ j))=Finset.Iic j by ext; simp]
    simp [Fin.card_Iic]
  have endpoint (j : Fin n) : directionalEndpointMass
      (directionalOrderedPrefix (fun _ : Fin n => (1:ℝ)) j) 1 = (((j.val+1:ℕ):ℝ≥0∞))⁻¹ := by
    have hj : 0 < (j.val:ℝ)+1 := by positivity
    rw [hprefix,directionalEndpointMass_eq zero_lt_one,if_pos hj,one_rpow,one_div,ENNReal.ofReal_inv_of_pos hj]
    simp [ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ j.val) zero_le_one]
  rw [← hc,h]
  simp_rw [endpoint]
  rw [← ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by finiteness))]
  congr 1
  exact_mod_cast (Fin.prod_univ_eq_prod_range (fun i : ℕ => i+1) n).trans
    (Finset.prod_range_add_one_eq_factorial n)

def simplexLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial:ℝ≥0∞) • volume.restrict (directionalOrderedSet n)

instance (n : ℕ) : IsProbabilityMeasure (simplexLaw n) := by
  constructor
  simp [simplexLaw,Measure.smul_apply,ordered_volume]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero n) (by finiteness)

/-- Durations of the n+1 successive free heat segments from zero to one. -/
def fraction {n : ℕ} (t : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  Fin.snoc (α := fun _ => ℝ) t (1:ℝ) i - Fin.cons (α := fun _ => ℝ) (0:ℝ) t i

theorem fractions_sum {n : ℕ} (t : Fin n → ℝ) : ∑ i, fraction t i = 1 := by
  simp only [fraction,Finset.sum_sub_distrib,Fin.sum_univ_castSucc (f := Fin.snoc (α := fun _ => ℝ) t (1:ℝ)),
    Fin.sum_univ_succ (f := Fin.cons (α := fun _ => ℝ) (0:ℝ) t),Fin.snoc_castSucc,Fin.snoc_last,Fin.cons_zero,Fin.cons_succ]
  ring

theorem fractions_positive {n : ℕ} {t : Fin n → ℝ} (ht : t∈directionalOrderedSet n) (i : Fin (n+1)) :
    0 < fraction t i := by
  obtain ⟨mono,inside⟩ := (directionalOrderedSet_mem_iff t).mp ht
  cases n with
  | zero => fin_cases i; simp [fraction,Fin.snoc_zero]
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [fraction,Fin.cons_zero,show (0:Fin (n+1+1))=(0:Fin (n+1)).castSucc by rfl,Fin.snoc_castSucc]
      simpa using (inside 0).1
    · rw [fraction,Fin.cons_succ]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [Fin.succ_last, (inside _).2]
      · rw [Fin.succ_castSucc,Fin.snoc_castSucc]
        exact sub_pos.mpr (mono (Fin.castSucc_lt_succ k))

/-- The sorted physical insertion times integrate against the unit chamber
law with the Duhamel factor t^n/n!, for every test of the actual times. -/
theorem physical_simplex_integral {n : ℕ} {t : ℝ} (ht : 0 < t) (f : (Fin n → ℝ) → ℝ) :
    (∫ s in (fun u : Fin n → ℝ => t • u) '' directionalOrderedSet n, f s) =
      t^n/(n.factorial:ℝ) * ∫ u, f (t • u) ∂simplexLaw n := by
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := t • ContinuousLinearMap.id ℝ _
  have hd (u : Fin n → ℝ) (_hu : u ∈ directionalOrderedSet n) :
      HasFDerivWithinAt (fun v : Fin n → ℝ => t • v) A (directionalOrderedSet n) u :=
    ((hasFDerivAt_id u).const_smul t).hasFDerivWithinAt
  have hi : Set.InjOn (fun v : Fin n → ℝ => t • v) (directionalOrderedSet n) :=
    (smul_right_injective _ ht.ne').injOn
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (directionalOrderedSet_open n).measurableSet hd hi]
  have hdet : A.det = t^n := by
    change LinearMap.det (t • (1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = _
    rw [LinearMap.det_smul,show LinearMap.det (1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1 from
      LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_fin]
  simp only [hdet,abs_of_pos (pow_pos ht n),smul_eq_mul,integral_const_mul,simplexLaw,
    integral_smul_measure,ENNReal.toReal_natCast]
  field_simp

/-- Expanding at fixed shared depth precedes the integration against the
free vacuum. A probe observable may enter the scalar weight. -/
def averagedSource {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Ω → ℝ) (W : Ω → PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∫ x, weight x * PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (W x)) ∂μ

theorem averaged_collections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Ω → ℝ) (W : Ω → PowerSeries ℝ) (hW : ∀ x, PowerSeries.constantCoeff (W x)=0) (n : ℕ) :
    PowerSeries.coeff n (averagedSource μ weight W) =
      ∫ x, weight x * ∑ k ∈ Finset.range (n+1), (k.factorial:ℝ)⁻¹ *
        ∑ l ∈ Finset.finsuppAntidiag (Finset.range k) n,
            ∏ i ∈ Finset.range k, PowerSeries.coeff (l i) (W x) ∂μ := by
  simp only [averagedSource,PowerSeries.coeff_mk,loop_collection_coeff _ (hW _) n]

theorem vacuum_constant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Ω → ℝ) (W : Ω → PowerSeries ℝ) (hW : ∀ x, PowerSeries.constantCoeff (W x)=0) :
    PowerSeries.constantCoeff (averagedSource μ weight W) = ∫ x, weight x ∂μ := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,averaged_collections μ weight W hW]
  simp

/-- The normalized source is uniquely determined by convolution with its
vacuum denominator, provided the one shared zero-field mass is nonzero. -/
theorem normalized_source_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (free : Ω → ℝ) (W : Ω → PowerSeries ℝ) (hW : ∀ x, PowerSeries.constantCoeff (W x)=0)
    (hZ : (∫ x, free x ∂μ)≠0) (N Q : PowerSeries ℝ) :
    Q = N*(averagedSource μ free W)⁻¹ ↔
      ∀ n, ∑ ij ∈ Finset.antidiagonal n, PowerSeries.coeff ij.1 Q *
          PowerSeries.coeff ij.2 (averagedSource μ free W) = PowerSeries.coeff n N := by
  let Z := averagedSource μ free W
  have h0 : PowerSeries.constantCoeff Z ≠ 0 := by rw [vacuum_constant μ free W hW]; exact hZ
  have hcancel : Z * Z⁻¹ = 1 := PowerSeries.mul_inv_cancel Z h0
  change Q=N*Z⁻¹ ↔ _
  constructor
  · intro he n
    rw [←PowerSeries.coeff_mul, he]
    change PowerSeries.coeff n (N*Z⁻¹*Z) = _
    rw [mul_assoc,mul_comm Z⁻¹ Z,hcancel,mul_one]
  · intro he
    have hh : Q*Z=N := by ext n; rw [PowerSeries.coeff_mul]; exact he n
    rw [←hh,mul_assoc,hcancel,mul_one]

/-- Actual elapsed times between ordered insertions in a slab of length T. -/
def elapsed {n : ℕ} (T : ℝ) (s : Fin n → ℝ) (i : Fin (n+1)) :=
  Fin.snoc (α := fun _ => ℝ) s T i - Fin.cons (α := fun _ => ℝ) 0 s i

private theorem elapsed_continuous {n : ℕ} (T : ℝ) (i : Fin (n+1)) :
    Continuous (fun s : Fin n → ℝ => elapsed T s i) := by
  apply Continuous.sub
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Fin n → ℝ => T))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun s : Fin n → ℝ => s j))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0:ℝ)))
    · simpa only [Fin.cons_succ] using (continuous_apply j : Continuous (fun s : Fin n → ℝ => s j))

private theorem elapsed_scaled {n : ℕ} (T : ℝ) (s : Fin n → ℝ) (i : Fin (n+1)) :
    elapsed T (T • s) i = T*fraction s i := by
  have h₁ (j : Fin (n+1)) : Fin.snoc (α := fun _ => ℝ) (T • s) T j =
      T*Fin.snoc (α := fun _ => ℝ) s 1 j := by
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Pi.smul_apply,smul_eq_mul]
  have h₂ (j : Fin (n+1)) : Fin.cons (α := fun _ => ℝ) 0 (T • s) j =
      T*Fin.cons (α := fun _ => ℝ) 0 s j := by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.smul_apply,smul_eq_mul]
  rw [elapsed,h₁,h₂,fraction,mul_sub]

private theorem routed_continuous {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (f : Line b → ℝ) (time : Fin n → Y → ℝ) (last : Y → ℝ)
    (ht : ∀ j, Continuous (time j)) (hl : Continuous last) (x : Line b) (d : ℕ) :
    Continuous (fun y => routed A a r sign vector (last y) f
      (List.ofFn (fun j => time j y)) x d) := by
  induction n generalizing x d with
  | zero =>
    simp only [List.ofFn_zero,routed]
    split
    · unfold heat
      fun_prop
    · exact continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ,routed]
    apply continuous_finset_sum
    intro l _
    apply continuous_finset_sum
    intro j _
    apply Continuous.mul
    · unfold heat
      fun_prop
    · split
      · exact ih (fun i => time i.succ) (fun i => ht i.succ) _ _
      · exact continuous_const

/-- The component trace is an ordinary Lebesgue-integrable function of the
ordered marks on each proper-time simplex, at every mode and source order. -/
theorem closed_coefficient_integrable {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r : ℝ)
    {T : ℝ} (hT : 0 < T) (k : NormalReciprocalLattice b) (d : ℕ) :
    IntegrableOn (fun s : Fin n → ℝ => (closedJet A a r (elapsed T s (Fin.last n))
      (List.ofFn fun j : Fin n => elapsed T s j.castSucc) k).coeff d)
      ((fun u : Fin n → ℝ => T • u) '' directionalOrderedSet n) := by
  let box := Icc (fun _ : Fin n => (0:ℝ)) (fun _ : Fin n => T)
  have hm : Continuous (fun s : Fin n → ℝ => (closedJet A a r (elapsed T s (Fin.last n))
      (List.ofFn fun j : Fin n => elapsed T s j.castSucc) k).coeff d) := by
    simp only [closedJet_coeff,statistics]
    apply Continuous.add <;> apply Continuous.sub <;> first
    | apply Continuous.const_smul; apply continuous_finset_sum; intro j _; apply routed_continuous <;>
        first | exact elapsed_continuous T _ | exact fun i => elapsed_continuous T _
    | apply routed_continuous <;> first | exact elapsed_continuous T _ | exact fun i => elapsed_continuous T _
  apply (hm.continuousOn.integrableOn_compact (K := box) isCompact_Icc).mono_set
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨_,hp⟩ := (directionalOrderedSet_mem_iff s).mp hs
  exact ⟨fun i => mul_nonneg hT.le (hp i).1.le, fun i => by
    change T*s i ≤ T
    exact mul_le_of_le_one_right hT.le (hp i).2.le⟩

/-- The integrated electric coefficient of the marked vector and ghost
Duhamel word, with its physical simplex Jacobian and all vertex signs. -/
theorem integrated_closed_coefficient {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r : ℝ)
    {T : ℝ} (hT : 0 < T) (k : NormalReciprocalLattice b) (d : ℕ) :
    (∫ s in (fun u : Fin n → ℝ => T • u) '' directionalOrderedSet n,
      (closedJet A a r (elapsed T s (Fin.last n)) (List.ofFn fun j : Fin n => elapsed T s j.castSucc) k).coeff d) =
      T^n/(n.factorial:ℝ) * ∫ u, statistics (fun sign vector j => routed A (sign • a) r sign vector
        (T*fraction u (Fin.last n)) (diagonalData (k,j))
        (List.ofFn fun i : Fin n => T*fraction u i.castSucc) (k,j) d) ∂simplexLaw n := by
  rw [physical_simplex_integral hT]
  simp only [closedJet_coeff,elapsed_scaled]

/-- A free word keeps its photon occurrences distinct through repeated
source labels, two-ended contacts and products of loops. -/
abbrev PhotonWords (ι : Type*) := MonoidAlgebra ℝ (FreeMonoid ι)

def occurrences : Label ι → FreeMonoid ι
  | .inl h => FreeMonoid.ofList [h]
  | .inr (h,g) => FreeMonoid.ofList [h,g]

def photonEvaluation (z : ι → ℝ) : PhotonWords ι →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ _ ℝ (FreeMonoid.lift z)

def fieldProbes (A : Probes b ι) (z : ι → ℝ) : Probes b ι :=
  {A with amplitude := fun h => A.amplitude h * z h}

omit [Fintype ι] in
private theorem field_vertex (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (x : Line b) (j : Slot) (l : Label ι) (z : ι → ℝ) :
    vertex (fieldProbes A z) a r sign vector x j l =
      vertex A a r sign vector x j l * FreeMonoid.lift z (occurrences l) := by
  cases l with
  | inl h => simp [vertex,fieldProbes,coupling,occurrences,FreeMonoid.lift_apply]; ring
  | inr hg => rcases hg with ⟨h,g⟩; simp [vertex,fieldProbes,coupling,occurrences,FreeMonoid.lift_apply]; ring

def photonRoutes (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) : List ℝ → Line b → ℕ → PhotonWords ι
  | [], x, n => MonoidAlgebra.single 1 (if n=0 then heat a last x*f x else 0)
  | s :: ss, x, n => ∑ l : Label ι, ∑ j : Slot,
      MonoidAlgebra.single (occurrences l) (heat a s x*vertex A a r sign vector x j l) *
        (if degree l ≤ n then photonRoutes A a r sign vector last f ss (next A x l j) (n-degree l) else 0)

theorem photonRoutes_eval (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (last : ℝ) (f : Line b → ℝ) (ss : List ℝ) (x : Line b) (n : ℕ) (z : ι → ℝ) :
    photonEvaluation z (photonRoutes A a r sign vector last f ss x n) =
      routed (fieldProbes A z) a r sign vector last f ss x n := by
  induction ss generalizing x n with
  | nil => simp [photonEvaluation,photonRoutes,routed]
  | cons s ss ih =>
    simp only [photonRoutes,map_sum,map_mul,routed]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : degree l ≤ n
    · rw [if_pos h,if_pos h,ih,field_vertex]
      simp only [photonEvaluation,MonoidAlgebra.lift_single,smul_eq_mul]
      have hf : next (fieldProbes A z) x l j = next A x l j := by cases l <;> rfl
      rw [hf]; ring
    · rw [if_neg h,if_neg h,map_zero,mul_zero,mul_zero]

/-- A marked loop with its same-mode trace closed at both ends. -/
structure Loop (b : NormalReciprocalBasis) where
  holonomy : OSFourSpace
  last : ℝ
  gaps : List ℝ
  mode : NormalReciprocalLattice b
  order : ℕ

def closedPhotonWords (A : Probes b ι) (r : ℝ) (L : Loop b) : PhotonWords ι :=
  statistics fun sign vector j => photonRoutes A (sign • L.holonomy) r sign vector
    L.last (diagonalData (L.mode,j)) L.gaps (L.mode,j) L.order

private theorem closedPhotonWords_eval (A : Probes b ι) (r : ℝ) (L : Loop b) (z : ι → ℝ) :
    photonEvaluation z (closedPhotonWords A r L) =
      (closedJet (fieldProbes A z) L.holonomy r L.last L.gaps L.mode).coeff L.order := by
  simp only [closedPhotonWords,closedJet_coeff,statistics,map_add,map_sub,map_smul,map_sum,photonRoutes_eval]

/-- Exact positional Wick expansion of the product of the actual marked
component traces for finitely many Fourier probes at arbitrary momenta.
Partners may be on the same vertex, in the same loop, or on different loops. -/
theorem closed_collection_wick {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ι → Ω → ℝ) (K : ι → ι → ℝ) (hW : OSWickMoments μ F K)
    (A : Probes b ι) (r : ℝ) (loops : List (Loop b)) :
    let B := (loops.map (closedPhotonWords A r)).prod
    let G := fun ω => (loops.map fun L =>
      (closedJet (fieldProbes A fun i => F i ω) L.holonomy r L.last L.gaps L.mode).coeff L.order).prod
    Integrable G μ ∧ (∫ ω, G ω ∂μ) =
      B.sum (fun word c => c * ((CurvatureWick.matchings word.toList.length word.toList).map
        (CurvatureWick.matchingWeight K)).sum) := by
  classical
  intro B G
  have hw (ω : Ω) : G ω = B.sum (fun word c => c * osMonomial F word.toList ω) := by
    have he : photonEvaluation (fun i => F i ω) B = G ω := by
      dsimp only [B,G]
      rw [map_list_prod,List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro L _
      apply closedPhotonWords_eval
    rw [←he,photonEvaluation,MonoidAlgebra.lift_apply]
    simp only [smul_eq_mul,FreeMonoid.lift_apply,osMonomial]
  have hi (w : FreeMonoid ι) : Integrable (fun ω => B w*osMonomial F w.toList ω) μ :=
    (hW.integrable w.toList).const_mul _
  have hG : Integrable G μ := by
    simp_rw [funext hw]
    exact integrable_finset_sum B.support (fun w _ => hi w)
  refine ⟨hG,?_⟩
  simp_rw [hw]
  change (∫ ω, ∑ w ∈ B.support, B w * osMonomial F w.toList ω ∂μ) = _
  rw [integral_finset_sum _ (fun w _ => hi w)]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul,hW.moment w.toList.length w.toList (by omega)]
  have he := CurvatureWick.wick_sum_over_matchings K id w.toList.length w.toList
  simpa only [List.map_id_fun,id_eq] using congrArg (B w * ·) he

/-- One block for each independent real Fourier quadrature. Every endpoint
in a block sees the same four projected Gaussian coordinates. -/
def quadratureMatrix {γ : Type*} [DecidableEq γ] (block : ι → γ) (p : γ → OSFourSpace)
    (v : ι → UnitVector OSFourSpace) : Matrix ι (γ × Fin 4) ℝ :=
  fun i g => if block i = g.1 then compressedMaxwellWeight (fun _ => 1) (p (block i)) (v i) g.2 else 0

def quadratureCov {γ : Type*} [DecidableEq γ] [Fintype γ] (block : ι → γ)
    (p : γ → OSFourSpace) (v : ι → UnitVector OSFourSpace) : Matrix ι ι ℝ :=
  let M := quadratureMatrix block p v
  M*M.conjTranspose

omit [Fintype ι] in
theorem quadrature_cov_entry {γ : Type*} [DecidableEq γ] [Fintype γ] (block : ι → γ)
    (p : γ → OSFourSpace) (v : ι → UnitVector OSFourSpace) (i j : ι) :
    quadratureCov block p v i j = if block i = block j then
      wilsonTransverseEntry (v i) (v j) (p (block i))/‖p (block i)‖^2 else 0 := by
  classical
  rw [quadratureCov,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,star_trivial,quadratureMatrix]
  rw [Finset.sum_eq_single (block i)]
  · by_cases he : block i = block j
    · simp only [←he,ite_true]
      rw [compressed_maxwell_gram]
      simp [WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,div_eq_mul_inv]
    · simp [he,Ne.symm he]
  · intro g _ hgi
    simp [Ne.symm hgi]
  · simp

theorem quadrature_cov_positive {γ : Type*} [DecidableEq γ] [Fintype γ] (block : ι → γ)
    (p : γ → OSFourSpace) (v : ι → UnitVector OSFourSpace) : (quadratureCov block p v).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

omit [Fintype ι] in
/-- Including both endpoint readouts gives exactly the sewn propagator of
the absolute graph bound. The two Fourier shifts in one quadrature may
have opposite signs, and the removed zero mode has zero covariance. -/
theorem harmonic_cov_entry {γ : Type*} [DecidableEq γ] [Fintype γ] (A : Probes b ι) (block : ι → γ)
    (p : γ → OSFourSpace) (hm : ∀ i, ‖(A.mode i:OSFourSpace)‖=‖p (block i)‖) (r : ℝ) (i j : ι) :
    exp (-r*‖(A.mode i:OSFourSpace)‖)*exp (-r*‖(A.mode j:OSFourSpace)‖)*
      quadratureCov block p A.axis i j =
      if block i=block j then sewnPhoton r (A.axis i) (A.axis j) (p (block i)) else 0 := by
  rw [quadrature_cov_entry,hm,hm]
  split_ifs with he
  · rw [←he,←exp_add,sewnPhoton,HeatLinkMarks.photon]
    rw [show -r*‖p (block i)‖ + -r*‖p (block i)‖ = -(2*r*‖p (block i)‖) by ring]
    ring
  · ring

/-- Positional Wick products under the actual projected Gaussian law of
the finite real Fourier quadratures. It may be singular. -/
theorem transverse_collection_wick {γ : Type*} [DecidableEq γ] [Fintype γ] [DecidableEq ι]
    (A : Probes b ι) (block : ι → γ) (p : γ → OSFourSpace) (r : ℝ) (loops : List (Loop b)) :
    let K := quadratureCov block p A.axis
    let μ := MarkedPhoton.photonProjectionLaw K (quadrature_cov_positive block p A.axis)
    let B := (loops.map (closedPhotonWords A r)).prod
    let G := fun z => (loops.map fun L =>
      (closedJet (fieldProbes A z) L.holonomy r L.last L.gaps L.mode).coeff L.order).prod
    Integrable G μ ∧ (∫ z, G z ∂μ) =
      B.sum (fun word c => c * ((CurvatureWick.matchings word.toList.length word.toList).map
        (CurvatureWick.matchingWeight K)).sum) :=
  closed_collection_wick _ _ _ (osMatrixGaussian_wick _ (quadrature_cov_positive block p A.axis)) A r loops

end UV.MarkedRoot.OrderedAction

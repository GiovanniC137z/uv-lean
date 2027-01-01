import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Newton divided differences at arbitrary positive knots, including repeated knots.
The square root identity gives a convolution recursion for the coefficients. -/
noncomputable section
namespace UV.MassNode
open Real Set Filter Finset
open scoped Topology ContDiff

abbrev Reg (f : ℝ → ℝ) := AnalyticOnNhd ℝ f (Ioi 0)
abbrev Nodes := ℕ → ℝ
def tail (X : Nodes) (i : ℕ) : Nodes := fun k => X (k+i)
def D : ℕ → (ℝ → ℝ) → Nodes → ℝ → ℝ
  | 0, f, _, y => f y
  | n+1, f, X, y => D n (dslope f (X 0)) (tail X 1) y

theorem regular {f : ℝ → ℝ} (h : Reg f) {a : ℝ} (ha : 0<a) : Reg (dslope f a) := by
  intro b hb
  by_cases e : b=a
  · subst b
    obtain ⟨p,hp⟩ := h a ha
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  apply AnalyticAt.congr _ (dslope_eventuallyEq_slope_of_ne f e).symm
  unfold slope; simp only [smul_eq_mul]
  exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr e)).mul ((h b hb).sub analyticAt_const)

theorem slope_rule {f g h : ℝ → ℝ} (hf : Reg f) (hg : Reg g) (_hh : Reg h)
    {a c : ℝ} (ha : 0<a) (he : ∀ z : ℝ, 0<z → h z = f z * g z + c*g z)
    (y : ℝ) (hy : 0<y) :
    dslope h a y = dslope f a y * g y + (f a+c)*dslope g a y := by
  by_cases e : y=a
  · subst y
    have heq : h =ᶠ[𝓝 a] fun z => f z*g z+c*g z := by
      filter_upwards [lt_mem_nhds ha] with z hz using he z hz
    rw [dslope_same,dslope_same,dslope_same,heq.deriv_eq]
    erw [((hf a ha).differentiableAt.hasDerivAt.mul
      (hg a ha).differentiableAt.hasDerivAt |>.add
      ((hg a ha).differentiableAt.hasDerivAt.const_mul c)).deriv]
    ring
  rw [dslope_of_ne _ e,dslope_of_ne _ e,dslope_of_ne _ e]
  simp only [slope_def_field,he y hy,he a ha]
  ring


theorem split {f g h : ℝ → ℝ} (hf : Reg f) (hg : Reg g)
    {c : ℝ} (he : ∀ z : ℝ, 0<z → h z = f z + c*g z)
    (n : ℕ) (X : Nodes) (hx : ∀ i, 0<X i)
    (y : ℝ) (hy : 0<y) : D n h X y = D n f X y + c*D n g X y := by
  induction n generalizing f g h X with
  | zero => exact he y hy
  | succ n ih =>
    simp only [D]
    refine ih (regular hf (hx 0)) (regular hg (hx 0)) ?_ _ (fun i => hx _)
    intro z hz
    by_cases e : z=X 0
    · subst z
      have heq : h =ᶠ[𝓝 (X 0)] fun z => f z+c*g z := by
        filter_upwards [lt_mem_nhds (hx 0)] with t ht using he t ht
      simp only [dslope_same,heq.deriv_eq]
      exact ((hf _ (hx 0)).differentiableAt.hasDerivAt.add
        ((hg _ (hx 0)).differentiableAt.hasDerivAt.const_mul c)).deriv
    simp only [dslope_of_ne _ e,slope_def_field,he z hz,he _ (hx 0)]
    ring

theorem product {f g : ℝ → ℝ} (hf : Reg f) (hg : Reg g) (n : ℕ)
    (X : Nodes) (hx : ∀ i, 0<X i) (y : ℝ) (hy : 0<y) :
    D n (fun z => f z*g z) X y =
    D n f X y * g y + ∑ i ∈ range n, D i f X (X i)*D (n-i) g (tail X i) y := by
  induction n generalizing f X with
  | zero => simp [D]
  | succ n ih =>
    have he (z : ℝ) (hz : 0<z) : dslope (fun z => f z*g z) (X 0) z =
        dslope f (X 0) z*g z + f (X 0)*dslope g (X 0) z := by
      simpa using slope_rule hf hg (fun x h => (hf x h).mul (hg x h)) (c:=0)
        (hx 0) (fun _ _ => by simp) z hz
    have hd := regular hf (hx 0)
    have ht : ∀ i, 0<tail X 1 i := fun _ => hx _
    rw [D,split (f:=fun z => dslope f (X 0) z * g z) (fun x h => (hd x h).mul (hg x h)) (regular hg (hx 0)) he n _ ht _ hy,
        ih hd _ ht, sum_range_succ',←add_assoc]
    simp only [D, Nat.add_sub_add_right, Nat.sub_zero]
    rfl

def F (P z : ℝ) := √(P^2+z^2)

theorem regF (P : ℝ) : Reg (F P) := by
  intro z hz
  have hp : 0<z := hz
  have h : ContDiffAt ℝ ω (fun t : ℝ => P^2+t^2) z := by fun_prop
  exact (h.sqrt (by dsimp; positivity)).analyticAt

theorem lower (P t : ℝ) : t ≤ F P t := le_sqrt_of_sq_le (by nlinarith [sq_nonneg P])

theorem first (P : ℝ) (X : Nodes) (y : ℝ) (ha : 0<X 0) (hy : 0<y) :
    0 ≤ D 1 (F P) X y ∧ D 1 (F P) X y ≤ 1 := by
  have he : D 1 (F P) X y = (y+X 0)/(F P y+F P (X 0)) := by
    simp only [D]
    by_cases e : y=X 0
    · subst y
      rw [dslope_same]
      have hd := (((hasDerivAt_id' (X 0)).pow 2).const_add (P^2)).sqrt
        (by dsimp; positivity)
      unfold F
      erw [hd.deriv]
      simp only [Pi.pow_apply]
      ring_nf
    rw [dslope_of_ne _ e,slope_def_field]
    have h1 : 0<F P y+F P (X 0) := by linarith [lower P y,lower P (X 0)]
    rw [div_eq_div_iff (sub_ne_zero.mpr e) h1.ne']
    have sq (z : ℝ) : F P z ^ 2 = P^2+z^2 := sq_sqrt (by positivity)
    nlinarith [sq y,sq (X 0)]
  rw [he]
  have h1 : 0<F P y+F P (X 0) := by linarith [lower P y,lower P (X 0)]
  exact ⟨by positivity,(div_le_one h1).mpr (add_le_add (lower _ _) (lower _ _))⟩

theorem quadratic (P : ℝ) (X : Nodes) (y : ℝ) (n : ℕ) :
    D (n+2) (fun z => F P z*F P z) X y = if n=0 then 1 else 0 := by
  have e : (fun z => F P z*F P z) = fun z => P^2+z^2 := by
    funext z; rw [←pow_two]; exact sq_sqrt (by positivity)
  have h (a : ℝ) : dslope (fun z => P^2+z^2) a = fun z => z+a := by
    funext z
    by_cases ez : z=a
    · subst z; erw [dslope_same,(((hasDerivAt_id' a).pow 2).const_add (P^2)).deriv]; ring
    rw [dslope_of_ne _ ez,slope_def_field,div_eq_iff (sub_ne_zero.mpr ez)]; ring
  have k (a b : ℝ) : dslope (fun z : ℝ => z+a) b = fun _ => 1 := by
    funext z
    by_cases ez : z=b
    · subst z; rw [dslope_same,((hasDerivAt_id' b).add_const a).deriv]
    rw [dslope_of_ne _ ez,slope_def_field,div_eq_iff (sub_ne_zero.mpr ez)]; ring
  have l (a b : ℝ) : dslope (fun _ : ℝ => a) b = fun _ => 0 := by
    funext z
    by_cases ez : z=b
    · subst z; rw [dslope_same,(hasDerivAt_const b a).deriv]
    rw [dslope_of_ne _ ez,slope_def_field]; simp
  have zeroD (d : ℕ) (Y : Nodes) : D d (fun _ => 0) Y y = 0 := by
    induction d generalizing Y with
    | zero => rfl
    | succ d ih => rw [D,l,ih]
  rw [e,D,h,D,k]
  cases n with
  | zero => simp [D]
  | succ n => rw [D,l,zeroD]; simp

end UV.MassNode

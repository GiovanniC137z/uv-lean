import UV.MagneticSharedBlocks

/-! The scalar probe is differentiated *after* averaging. The
three logarithms in the connected response remain regular. -/
noncomputable section
open Real
namespace UV.MagneticReturn

def Jet (g d e : ℝ → ℝ) := (∀ x, HasDerivAt g (d x) x) ∧ ∀ x, HasDerivAt d (e x) x
def H (z d e : ℝ) := (e*z - d*d)/z^2

theorem Jet.sub {g d e f u v : ℝ → ℝ} (a : Jet g d e) (b : Jet f u v) :
    Jet (fun x => g x - f x) (fun x => d x-u x) (fun x => e x-v x) :=
  ⟨fun x => (a.1 x).sub (b.1 x),fun x => (a.2 x).sub (b.2 x)⟩

theorem Jet.log {g d e : ℝ → ℝ} (a : Jet g d e) (hg : ∀ x, 0 < g x) :
    Jet (fun x => Real.log (g x)) (fun x => d x/g x) (fun x => H (g x) (d x) (e x)) :=
  ⟨fun x => (a.1 x).log (hg x).ne',fun x => (a.2 x).div (a.1 x) (hg x).ne'⟩

theorem Jet.value {g d e : ℝ → ℝ} (a : Jet g d e) (x : ℝ) :
    deriv (deriv g) x = e x := by
  have eq : deriv g = d := funext fun y => (a.1 y).deriv
  rw [eq,(a.2 x).deriv]

def single1 (k a : ℝ) := -(ρ*χ1 (k+a))
def single2 (k a : ℝ) := -(ρ*χ2 (k+a))
def both1 (k l a : ℝ) := -(ρ*(χ1 (k+a)+χ1 (l+a))) + ρ^2*(χ1 (k+l+2*a)*2)
def both2 (k l a : ℝ) := -(ρ*(χ2 (k+a)+χ2 (l+a))) + ρ^2*(χ2 (k+l+2*a)*4)
def connected (k l a : ℝ) := log (joint k l a) - log (Z k a) - log (Z l a)
def ridge (y : ℝ) := 1+ρ^2*χ y

private theorem shifted (k x : ℝ) :
    HasDerivAt (fun a => χ (k+a)) (χ1 (k+x)) x ∧
    HasDerivAt (fun a => χ1 (k+a)) (χ2 (k+x)) x := by
  have h := (hasDerivAt_id' x).const_add k
  have d := χ_jet (k+x)
  exact ⟨by simpa only [Function.comp_def,mul_one] using d.1.comp x h,
    by simpa only [Function.comp_def,mul_one] using d.2.comp x h⟩

theorem single_jet (k : ℝ) : Jet (Z k) (single1 k) (single2 k) :=
  ⟨fun x => ((shifted k x).1.const_mul ρ).const_sub 1,
   fun x => ((shifted k x).2.const_mul ρ).neg⟩

theorem both_jet (k l : ℝ) : Jet (joint k l) (both1 k l) (both2 k l) := by
  have d (x : ℝ) := (((hasDerivAt_id' x).const_mul 2).const_add (k+l))
  have e (x : ℝ) := χ_jet (k+l+2*x)
  constructor
  · intro x
    convert ((((shifted k x).1.add (shifted l x).1).const_mul ρ).const_sub 1).add
      (((e x).1.comp x (d x)).const_mul (ρ^2)) using 1
    simp only [both1,mul_one]
  intro x
  convert ((((shifted k x).2.add (shifted l x).2).const_mul ρ).neg).add
    ((((e x).2.comp x (d x)).mul_const 2).const_mul (ρ^2)) using 1
  unfold both2
  ring

theorem connected_response (k l : ℝ) :
    deriv (deriv (connected k l)) 0 =
      H (joint k l 0) (both1 k l 0) (both2 k l 0) -
        H (Z k 0) (single1 k 0) (single2 k 0) - H (Z l 0) (single1 l 0) (single2 l 0) := by
  have hk (w x : ℝ) : 0 < Z w x := lt_of_lt_of_le (by norm_num) (Z_lower w w x).1
  have hj (x : ℝ) : 0 < joint k l x := lt_of_lt_of_le (by norm_num) (Z_lower k l x).2
  exact ((((both_jet k l).log hj).sub ((single_jet k).log (hk k))).sub
    ((single_jet l).log (hk l))).value 0

theorem ridge_pos (y : ℝ) : 0 < ridge y :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (χ_bound y).1)

theorem ridge_hessian (y : ℝ) :
    deriv (deriv (fun x => log (ridge x))) y = H (ridge y) (ρ^2*χ1 y) (ρ^2*χ2 y) := by
  have q : Jet ridge (fun x => ρ^2*χ1 x) (fun x => ρ^2*χ2 x) :=
    ⟨fun x => ((χ_jet x).1.const_mul (ρ^2)).const_add 1,fun x => (χ_jet x).2.const_mul (ρ^2)⟩
  exact (q.log ridge_pos).value y

end UV.MagneticReturn

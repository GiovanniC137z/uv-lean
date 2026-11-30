import UV.WilsonWienerAllModes

/-! The length Fourier algebra is closed under the spin adjoint, and
its absolutely convergent real logarithm has a quadratic remainder. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem Represents.add {B C : ℝ} {F G : Symbol} (hf : Represents B F) (hg : Represents C G) :
    Represents (B+C) (fun x => F x + G x) := by
  obtain ⟨a,sa,ba,ea⟩ := hf
  obtain ⟨b,sb,bb,eb⟩ := hg
  have sc := sa.add sb
  have ss := sc.of_nonneg_of_le (fun k => norm_nonneg (a k+b k)) (fun k => norm_add_le (a k) (b k))
  refine ⟨fun k => a k + b k, ss, ?_, fun x => ?_⟩
  · exact (ss.tsum_le_tsum (fun k => norm_add_le (a k) (b k)) sc).trans ((sa.tsum_add sb) ▸ add_le_add ba bb)
  · have h (f : Frequency → DiracMatrix) (sf : Summable (fun k => ‖f k‖)) :
        Summable (fun k => mFourier k x • f k) := Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using sf)
    simp only [smul_add,(h a sa).tsum_add (h b sb),ea,eb]

theorem Represents.adjoint {B : ℝ} {F : Symbol} (h : Represents B F) :
    Represents B (fun x => (F x)ᴴ) := by
  obtain ⟨a,s,b,e⟩ := h
  let v := fun q => (a q)ᴴ
  have sv : Summable (fun q => ‖v q‖) := by simpa only [v,Matrix.l2_opNorm_conjTranspose] using s
  have b' : (∑' q,‖v q‖) ≤ B := by simpa only [v,Matrix.l2_opNorm_conjTranspose] using b
  convert of_atoms (fun q : Frequency => -q) v sv b' using 1
  funext x; rw [←e x]
  change star (∑' q, mFourier q x • a q) = _
  simp only [tsum_star,star_smul,Complex.star_def,mFourier_neg,v,Matrix.star_eq_conjTranspose]

/-- Scalar spin matrix, used for the real determinant of the four-component symbol. -/
def realSpin (t : ℝ) : DiracMatrix := (t : ℂ) • 1

theorem realSpin_pow (t : ℝ) (n : ℕ) : realSpin t ^ n = realSpin (t^n) := by
  simp only [realSpin,smul_pow,one_pow,Complex.ofReal_pow]

theorem Represents.real_scale {B : ℝ} {f : LengthTorus → ℝ}
    (h : Represents B (fun x => realSpin (f x))) (c : ℝ) :
    Represents (|c| * B) (fun x => realSpin (c*f x)) := by
  simpa only [realSpin,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_mul,mul_smul] using h.scale (c : ℂ)

theorem Represents.real_add {B C : ℝ} {f g : LengthTorus → ℝ}
    (hf : Represents B (fun x => realSpin (f x))) (hg : Represents C (fun x => realSpin (g x))) :
    Represents (B+C) (fun x => realSpin (f x+g x)) := by
  simpa only [realSpin,Complex.ofReal_add,add_smul] using hf.add hg

theorem log_quadratic_budget {B : ℝ} {f : LengthTorus → ℝ}
    (h : Represents B (fun x => realSpin (f x))) (h0 : 0 ≤ B) (hb : B ≤ 1/2) :
    Represents (2*B^2) (fun x => realSpin (log (1+f x)-f x)) := by
  let a := fun n : ℕ => (-1:ℝ)^(n+1)/(n+2)
  have an (n : ℕ) : |a n| ≤ 1 := by
    dsimp only [a]
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity : 0≤(n:ℝ)+2)]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have term (n : ℕ) : Represents (B^(n+2)) (fun x => realSpin (a n*(f x)^(n+2))) := by
    have hp := h.powers (n+2)
    simp only [realSpin_pow] at hp
    exact (hp.real_scale (a n)).weaken (mul_le_of_le_one_left (pow_nonneg h0 _) (an n))
  have lt1 : B<1 := by linarith
  have geom := summable_geometric_of_lt_one h0 lt1
  have ss : Summable (fun n : ℕ => B^(n+2)) := by simpa only [pow_add] using geom.mul_right (B^2)
  have econ : (∑' n : ℕ,B^(n+2)) ≤ 2*B^2 := by
    simp only [pow_add,geom.tsum_mul_right,tsum_geometric_of_lt_one h0 lt1]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [inv_eq_one_div]; apply (div_le_iff₀ (by linarith : 0<1-B)).mpr; linarith
  have sum := (represents_series term ss).weaken econ
  convert sum using 1
  funext x; symm
  have hx : |f x| ≤ B := by simpa [realSpin,norm_smul,Real.norm_eq_abs] using h.bound x
  have ser := hasSum_pow_div_log_of_abs_lt_one (x:= -f x) ((abs_neg _).trans_lt (hx.trans_lt lt1))
  have tail := ((hasSum_nat_add_iff' 1).mpr ser).neg
  have eq : HasSum (fun n : ℕ => a n*(f x)^(n+2)) (log (1+f x)-f x) := by
    convert tail using 1
    · funext n
      simp only [a,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
      ring
    · simp; ring
  exact ((Complex.hasSum_ofReal.mpr eq).smul_const (1 : DiracMatrix)).tsum_eq

end UV.WilsonWiener

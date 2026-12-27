import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Two independently labelled external probes of a shifted determinant.
Only monomials of degree at most one in each probe can contribute.
The first charge derivative is absent on the nonzero modes of a closed
loop. The cubic coefficient can therefore be completely arbitrary. -/

noncomputable section
namespace UV.MarkedRay

set_option maxHeartbeats 1000000

def linearSlots (a b c d x y : ℝ) : ℝ := a + b * x + (c + d * x) * y

def extractSlots (f : ℝ → ℝ → ℝ) : ℝ := deriv (fun x => deriv (f x) 0) 0

theorem second_slot (a b c d x : ℝ) :
    HasDerivAt (linearSlots a b c d x) (c + d * x) 0 := by
  simpa only [mul_one] using
    (((hasDerivAt_id' (0 : ℝ)).const_mul (c + d * x)).const_add (a + b * x))

theorem shifted_pair (a b c d : ℝ) :
    extractSlots (linearSlots a b c d) = d := by
  unfold extractSlots
  simp_rw [(second_slot a b c d _).deriv]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul d).const_add c).deriv

/-- At charge four the exponential has its single quartic term and
half the square of its quadratic term. Differentiating gives both
placements of the probes on separate quadratic factors. -/
theorem shifted_product (a b c d A B C D : ℝ) :
    extractSlots (fun x y => linearSlots A B C D x y + (1/2:ℝ) * linearSlots a b c d x y ^ 2) =
      D + a*d + b*c := by
  have h (x : ℝ) :
      deriv (fun y => linearSlots A B C D x y + (1/2:ℝ) * linearSlots a b c d x y ^ 2) 0 =
        C + D * x + (a + b * x) * (c + d * x) := by
    rw [((second_slot A B C D x).add
      (((second_slot a b c d x).pow 2).const_mul (1/2:ℝ))).deriv]
    simp only [linearSlots, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  unfold extractSlots
  simp_rw [h]
  have g (u v : ℝ) : HasDerivAt (fun x => u + v * x) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul v).const_add u)
  rw [((g C D).add ((g a b).mul (g c d))).deriv]
  ring

/-- Two free probe labels in the Taylor tensor of order n give n(n-1)
positions. The remaining slots are the two contracted Maxwell fields
at order four. -/
def probeWeight (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) / Nat.factorial n

theorem probe_weights : probeWeight 2 = 1 ∧ probeWeight 4 = 1/2 := by
  norm_num [probeWeight,Nat.factorial]

/-- P is the quadratic tensor on two fluctuating fields. T is the
quartic tensor with both probes inserted. U and W are the two linear
Fourier factors after a single insertion on each quadratic tensor. -/
def shiftedFourth (V k P T U W : ℝ) : ℝ :=
  let Q := linearSlots (V / 2 * P) (V * k * U) (V * k * W) (V * probeWeight 2 * k)
  let H := linearSlots 0 0 0 (V * probeWeight 4 * T)
  extractSlots (fun x y => H x y + (1/2:ℝ) * Q x y ^ 2)

theorem shifted_fourth (V k P T U W : ℝ) :
    shiftedFourth V k P T U W =
      V / 2 * T + V / 2 * P * (V * k) + (V * k) ^ 2 * (U * W) := by
  unfold shiftedFourth
  rw [shifted_product, probe_weights.1, probe_weights.2]
  ring

/-- Evaluation of the three quadratic tensors by a contraction.
The following identity justifies this linear operation before any
infinite sum or depth average is taken. -/
def pairRead (f : ℝ → ℝ → ℝ → ℝ → ℝ) (P T X : ℝ) : ℝ :=
  f 1 0 0 0 * P + f 0 1 0 0 * T + f 0 0 1 1 * X

theorem slot_decomposition (V k P T U W : ℝ) :
    shiftedFourth V k P T U W = pairRead (shiftedFourth V k) P T (U * W) := by
  simp only [pairRead, shifted_fourth]
  ring

theorem conditional_contraction {V : ℝ} (hV : 0 < V) (c k P T : ℝ) :
    c ^ 2 / V * pairRead (shiftedFourth V k) P T (c / V) =
      c ^ 2 * (T/2) + c ^ 3 * k ^ 2 + V/2 * P * (c ^ 2 * k) := by
  simp only [pairRead, shifted_fourth]
  field_simp
  ring

end UV.MarkedRay

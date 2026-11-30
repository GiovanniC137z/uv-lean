import UV.WilsonWienerScalar

/-! Uniform length Fourier control of the logarithmic determinant remainder
of a massive Euclidean Clifford spin symbol at large principal momentum. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix Matrix.Norms.L2Operator

private theorem dirac_adjoint (u : ℝ) (v : DiracMomentum) :
    (freeDiracSymbol u v)ᴴ = freeDiracNumerator u v := by
  simp [freeDiracSymbol,freeDiracNumerator,Matrix.conjTranspose_smul,wilson_slash_hermitian]

theorem clifford_log_budget {B p : ℝ} (hp : 0<p) (hB : 0≤B) (high : 8*B≤p)
    {u : LengthTorus → ℝ} {v : LengthTorus → DiracMomentum}
    (h : Represents B (fun x => freeDiracSymbol (u x) (v x))) :
    Represents (38*B^2/p^2) (fun x => realSpin
      (2*log (((p+u x)/p)^2+(‖v x‖/p)^2) - 4*((p+u x)/p-1))) := by
  let q := fun x => ‖v x‖^2+(u x)^2
  let b := B/p
  have nneg : 0≤b := div_nonneg hB hp.le
  have small : b≤1/8 := (div_le_iff₀ hp).mpr (by linarith)
  have inv : |p⁻¹|=p⁻¹ := abs_of_pos (inv_pos.mpr hp)
  have inv2 : |(p^2)⁻¹|=(p^2)⁻¹ := abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp))
  have lin : Represents (B+B) (fun x => realSpin (u x+u x)) := by
    convert h.add h.adjoint using 1
    funext x
    rw [dirac_adjoint]
    simp only [freeDiracSymbol,freeDiracNumerator,realSpin,Complex.ofReal_add,add_smul,neg_smul]
    abel
  have quad : Represents (B*B) (fun x => realSpin (q x)) := by
    simpa only [dirac_adjoint,freeDiracSymbol_mul_numerator,q,realSpin] using h.product h.adjoint
  let s := fun x => p⁻¹*(u x+u x)+(p^2)⁻¹*q x
  have quad' : Represents (b^2) (fun x => realSpin ((p^2)⁻¹*q x)) := by
    convert quad.real_scale (p^2)⁻¹ using 1
    rw [inv2]; dsimp only [b]; ring
  have lin' : Represents (2*b) (fun x => realSpin (p⁻¹*(u x+u x))) := by
    convert lin.real_scale p⁻¹ using 1
    rw [inv]; dsimp only [b]; ring
  have bs : Represents (3*b) (fun x => realSpin (s x)) :=
    (lin'.real_add quad').weaken (by nlinarith only [mul_nonneg nneg (show 0≤1-b by linarith)])
  have logpart := log_quadratic_budget bs (by positivity) (by linarith)
  have both := (logpart.real_scale 2).real_add (quad'.real_scale 2)
  convert both using 1
  · rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; dsimp only [b]; ring
  · funext x; apply congrArg realSpin
    have eq : ((p+u x)/p)^2+(‖v x‖/p)^2 = 1+s x := by
      dsimp only [s,q]; field_simp; ring
    rw [eq]; dsimp only [s]; field_simp; ring

def extensionOffset (w : ℝ) (k : Frequency) (x : LengthTorus) : ℝ :=
  -(w*∑ j,(modeWave k j x).re)

theorem hop_clifford (R : ℝ → ℝ) (w : ℝ) (k : Frequency) (x : LengthTorus) :
    extensionHop R w k x = freeDiracSymbol (extensionOffset w k x) (extensionMomentum R k x) := by
  simp only [extensionHop,Finset.sum_sub_distrib,←Finset.smul_sum,←Finset.sum_smul,freeDiracSymbol,
    diracSlash,extensionMomentum,PiLp.toLp_apply,extensionOffset,Complex.ofReal_neg,Complex.ofReal_mul,
    ←Finset.mul_sum,Complex.ofReal_sum,neg_smul]
  rfl

/-- The signed linear spin trace is removed before the logarithmic modes
are summed over the charged lattice. -/
def logMode (m w : ℝ) (R : ℝ → ℝ) (k : Frequency) (x : LengthTorus) : ℝ :=
  let p := wilsonPrincipal m w k
  2*log ((extensionMass m w k x/p)^2+(‖extensionMomentum R k x‖/p)^2) -
    4*(extensionMass m w k x/p-1)

theorem high_log_mode {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) {R : ℝ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, Represents B (extensionHop R w k)) (k : Frequency)
    (high : 8*B ≤ wilsonPrincipal m w k) :
    Represents (38*B^2/(wilsonPrincipal m w k)^2) (fun x => realSpin (logMode m w R k x)) := by
  have pos : 0 < wilsonPrincipal m w k := by unfold wilsonPrincipal; positivity
  have rep := h k
  simp_rw [funext (hop_clifford R w k)] at rep
  simpa only [logMode,extensionMass,extensionOffset,sub_eq_add_neg] using clifford_log_budget pos hB high rep

end UV.WilsonWiener

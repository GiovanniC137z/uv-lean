import UV.ContinueWilsonSpinNorm
import UV.SpectralLapseRay

/-! Chirality-preserving endpoint maps cannot import the scalar mass
numerator into the opposite-chirality block. The comparison uses the
operator norm on the original four spin components. -/
noncomputable section
namespace UV.SpectralLapse
open MeasureTheory Real UV.SectorPlane
open scoped Matrix Matrix.Norms.L2Operator
local instance blockMeas : MeasurableSpace DiracMatrix := borel _
local instance blockBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem projection_norm {P : DiracMatrix} (h : Pᴴ=P) (p : P*P=P) : ‖P‖≤1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [h,p] at e
  nlinarith

def vectorWeight (m α N : ℝ) (k : OSFourSpace) (r : ℝ) :=
  r^(-N) * (exp (-(r^α)*‖k‖^2)/(m^2+‖k‖^2*exp (-2*r^α*‖k‖^2)))

def openBlock (m α : ℝ) (k : OSFourSpace) (P Q L R : DiracMatrix) (r : ℝ) :=
  P*(L*freeDiracPropagator m (exp (-(r^α)*‖k‖^2) • k)*R)*Q

private theorem pointwise_block (m α N M C : ℝ) (k : OSFourSpace)
    {P Q L R : DiracMatrix} (p : ‖P‖≤1) (q : ‖Q‖≤1) (orth : P*Q=0)
    (left : P*L=L*P) (right : R*Q=Q*R) (r : ℝ)
    (size : ‖L‖*‖R‖≤C*(1+‖k‖)^M*r^(-N)) :
    ‖openBlock m α k P Q L R r‖ ≤ C*(1+‖k‖)^M*‖k‖*vectorWeight m α N k r := by
  let t := exp (-(r^α)*‖k‖^2)
  let v := t • k
  let X := (-Complex.I) • diracSlash v
  let d := ‖v‖^2+m^2
  have h : openBlock m α k P Q L R r = (d:ℂ)⁻¹ • (L*(P*X*Q)*R) := by
    change P*(L*((d:ℂ)⁻¹ • (X + (m:ℂ) • 1))*R)*Q=_
    simp only [mul_smul_comm,smul_mul_assoc]
    congr 1
    rw [←mul_assoc,←mul_assoc,←mul_assoc,left,mul_assoc _ R Q,right]
    simp only [mul_assoc]
    have hz : P*(Q*R)=0 := by rw [←mul_assoc,orth,zero_mul]
    simp only [add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,hz,smul_zero,add_zero]
  have hn : ‖X‖=t*‖k‖ := by
    rw [show X=(-Complex.I) • diracSlash v from rfl,norm_smul,norm_neg,Complex.norm_I,one_mul,
      wilson_slash_opnorm,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  have hd : d = m^2+‖k‖^2*exp (-2*r^α*‖k‖^2) := by
    unfold d v t
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow, pow_two (exp _),←exp_add,
      show -(r^α)*‖k‖^2 + -(r^α)*‖k‖^2 = -2*r^α*‖k‖^2 by ring]
    ring
  have hx : ‖P*X*Q‖≤‖X‖ := (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) q).trans
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) p)))
  have hb : ‖L*(P*X*Q)*R‖ ≤ (‖L‖*‖R‖)*‖X‖ := by
    refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
    ring
  rw [h,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (show 0≤d by unfold d; positivity)]
  apply (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right size (norm_nonneg _)))
    (by unfold d; positivity : 0≤d⁻¹)).trans_eq
  rw [hn,hd,vectorWeight]
  unfold t
  ring

theorem integrated_open_block (μ : Measure ℝ) {m α : ℝ} (hm : 0<m)
    (N M C : ℝ) (k : OSFourSpace) {P Q : DiracMatrix}
    (ps : Pᴴ=P) (pi : P*P=P) (qs : Qᴴ=Q) (qi : Q*Q=Q) (orth : P*Q=0)
    (L R : ℝ → DiracMatrix) (ml : Measurable L) (mr : Measurable R)
    (left : ∀ r,P*L r=L r*P) (right : ∀ r,R r*Q=Q*R r)
    (pos : ∀ᵐ r ∂μ,0<r) (size : ∀ᵐ r ∂μ, ‖L r‖*‖R r‖≤C*(1+‖k‖)^M*r^(-N))
    (moment : Integrable (fun r => r^(-N)) μ) :
    Integrable (vectorWeight m α N k) μ ∧
    Integrable (fun r => openBlock m α k P Q (L r) (R r) r) μ ∧
    ‖∫ r,openBlock m α k P Q (L r) (R r) r ∂μ‖ ≤
      C*(1+‖k‖)^M*‖k‖ * ∫ r,vectorWeight m α N k r ∂μ := by
  have i : Integrable (vectorWeight m α N k) μ := by
    apply (moment.mul_const (1/m^2)).mono' (Measurable.aestronglyMeasurable (by unfold vectorWeight; fun_prop))
    filter_upwards [pos] with r hr
    have hr' := rpow_pos_of_pos hr α
    unfold vectorWeight
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr'.le) (sq_nonneg _)))
      (by positivity) (le_add_of_nonneg_right (by positivity))) (by positivity)
  have meas : Measurable (fun r => openBlock m α k P Q (L r) (R r) r) := by
    unfold openBlock freeDiracPropagator freeDiracNumerator diracSlash
    fun_prop
  have bound : ∀ᵐ r ∂μ, ‖openBlock m α k P Q (L r) (R r) r‖ ≤
      C*(1+‖k‖)^M*‖k‖*vectorWeight m α N k r := by
    filter_upwards [size] with r h
    exact pointwise_block m α N M C k (projection_norm ps pi) (projection_norm qs qi)
      orth (left r) (right r) r h
  have dom := i.const_mul (C*(1+‖k‖)^M*‖k‖)
  refine ⟨i,dom.mono' meas.aestronglyMeasurable bound,?_⟩
  rw [←integral_const_mul]
  exact norm_integral_le_of_norm_le dom bound

end UV.SpectralLapse

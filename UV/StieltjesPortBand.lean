import UV.LocalFinishPort
import Mathlib.Analysis.Matrix.Order

/-! Residue test for arbitrary finite families of Hermitian ports.
The positive matrix measure and its weak Stieltjes integral are
specified by all scalar quadratic forms. -/
noncomputable section
namespace UV.PortBand
open MeasureTheory Matrix Set
open scoped MatrixOrder ComplexOrder ENNReal
variable {ι : Type*} [Fintype ι] {s t X : ℝ}

theorem band (ν : Measure ℝ) (hp : ∀ᵐ z ∂ν,0≤z)
    (hX : 0<X) (hs : 0<s) (_ht : s≤t) (hf : ν (Icc s t) ≠ ∞)
    (hi : Integrable (fun z => (z+X)⁻¹) ν) :
    X/(t+X)*ν.real (Icc s t) ≤ X*(∫ z,(z+X)⁻¹ ∂ν) := by
  rw [div_eq_mul_inv,mul_assoc,mul_comm ((t+X)⁻¹),←smul_eq_mul (ν.real (Icc s t)) ((t+X)⁻¹),←setIntegral_const]
  apply mul_le_mul_of_nonneg_left _ hX.le
  refine le_trans (integral_mono_ae (integrableOn_const (hs:=hf)) hi.integrableOn ?_)
    (setIntegral_le_integral hi ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [←one_div (t+X)]
    exact one_div_le_one_div_of_le (show 0<z+X by linarith [hz.1]) (show z+X≤t+X by linarith [hz.2]) |>.trans_eq (one_div _)
  · filter_upwards [hp] with z hz
    exact inv_nonneg.mpr (add_nonneg hz hX.le)

theorem matrix_band {R K : Matrix ι ι ℂ} (ν : (ι → ℂ) → Measure ℝ)
    (hX : 0<X) (hs : 0<s) (ht : s≤t)
    (hp : ∀ v,∀ᵐ z ∂ν v,0≤z)
    (hf : ∀ v,ν v (Icc s t) ≠ ∞)
    (hi : ∀ v,Integrable (fun z => (z+X)⁻¹) (ν v))
    (hr : R.IsHermitian) (hk : K.IsHermitian)
    (hR : ∀ v : ι → ℂ,star v ⬝ᵥ (R *ᵥ v) = ((ν v).real (Icc s t):ℂ))
    (hK : ∀ v : ι → ℂ,star v ⬝ᵥ (K *ᵥ v) = ((X*(∫ z,(z+X)⁻¹ ∂ν v):ℝ):ℂ)) :
    (K-(X/(t+X)) • R).PosSemidef := by
  constructor
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,hk.eq,hr.eq]
  · intro v
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,hK,hR,Complex.real_smul,
      ← Complex.ofReal_mul,←Complex.ofReal_sub]
    have h := sub_nonneg.mpr (band _ (hp v) hX hs ht (hf v) (hi v))
    exact ⟨h,rfl⟩

variable [DecidableEq ι]

theorem positive_trace {D K : Matrix ι ι ℂ} (hd : D.PosSemidef) (hk : K.PosSemidef) :
    0 ≤ trace (D*K) := by
  have h := hd.mul_mul_conjTranspose_same (CFC.sqrt K)
  have hu : (CFC.sqrt K).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [hu.1.eq] at h
  have hsq : CFC.sqrt K*CFC.sqrt K=K := CFC.sqrt_mul_sqrt_self K hk.nonneg
  conv_rhs => rw [←hsq,trace_mul_cycle' D,←mul_assoc]
  exact h.trace_nonneg

theorem comparison {D Z K R : Matrix ι ι ℂ} (hX : 0<X) (ht : 0<t)
    (hd : D.PosSemidef) (hr : R.PosSemidef)
    (hD : (D-X⁻¹ • Z).PosSemidef)
    (hK : (K-(X/(t+X)) • R).PosSemidef) :
    (trace (Z*R)).re/(t+X) ≤ (trace (D*K)).re := by
  have a := (positive_trace hd hK).1
  have b := (positive_trace hD hr).1
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,trace_sub,trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.zero_re] at a b
  have h := mul_le_mul_of_nonneg_left (sub_nonneg.mp b) (show 0≤X/(t+X) by positivity)
  refine le_trans ?_ (h.trans (sub_nonneg.mp a))
  apply le_of_eq
  field_simp

theorem residue {D Z R K : Matrix ι ι ℂ} (ν : (ι → ℂ) → Measure ℝ)
    (hX : 0<X) (hs : 0<s) (ht : s≤t)
    (hp : ∀ v,∀ᵐ z ∂ν v,0≤z)
    (hf : ∀ v,ν v (Icc s t) ≠ ∞)
    (hi : ∀ v,Integrable (fun z => (z+X)⁻¹) (ν v))
    (hr : R.PosSemidef) (hk : K.IsHermitian)
    (hR : ∀ v : ι → ℂ,star v ⬝ᵥ (R *ᵥ v) = ((ν v).real (Icc s t):ℂ))
    (hK : ∀ v : ι → ℂ,star v ⬝ᵥ (K *ᵥ v) = ((X*(∫ z,(z+X)⁻¹ ∂ν v):ℝ):ℂ))
    (hz : Z.PosSemidef) (hD : (D-X⁻¹ • Z).PosSemidef) :
    trace (Z*R)/((t+X:ℝ):ℂ) ≤ trace (D*K) := by
  have ha := matrix_band ν hX hs ht hp hf hi hr.1 hk hR hK
  have hb : 0<t := hs.trans_le ht
  have hd : D.PosSemidef := by
    simpa only [sub_add_cancel] using hD.add (hz.smul (inv_pos.mpr hX).le)
  have hk' : K.PosSemidef := by
    simpa only [sub_add_cancel] using ha.add (hr.smul (show 0≤X/(t+X) by positivity))
  have h := comparison hX hb hd hr hD ha
  have eq {w : ℂ} (hw : 0≤w) : w=↑w.re := Complex.ext rfl hw.2.symm
  rw [eq (positive_trace hz hr),eq (positive_trace hd hk'),← Complex.ofReal_div]
  exact ⟨h,rfl⟩

end UV.PortBand

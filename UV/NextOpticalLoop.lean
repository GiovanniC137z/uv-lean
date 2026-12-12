import UV.NextOpticalWard
import UV.ContinueTwoBandSpectralIntegral

/-! Uniform straight-link first and second variations, the actual two-resolvent
current trace, and the one-resolvent contact. Both loop integrals converge
absolutely in the Euclidean clock and all three spatial momenta. -/
noncomputable section
namespace UV.SectorPlane.UniformOptical
open MeasureTheory Real Matrix
open scoped SchwartzMap RealInnerProductSpace Matrix.Norms.L2Operator

variable {m σ : ℝ}

theorem uniform_mark (g : ℝ) (hσ : 0<σ) (u : UnitVector Spatial) (k : Spatial) :
    twoBandGaussianWilsonMark g σ (fun _ : Fin 1 => u) 0 (fun _ => 0) k =
      first (hop g hσ) u k ∧
    twoBandGaussianWilsonMark g σ (fun _ : Fin 2 => u) 0 (fun _ => 0) k =
      first (first (hop g hσ) u) u k := by
  let t := hop g hσ
  have eq : twoBandSpatialHop g σ = ⇑t := (funext (hop_value g hσ)).symm
  simp only [twoBandGaussianWilsonMark,twoBandGaussianMarkAverage,smul_zero,
    Finset.sum_const_zero,add_zero,integral_const,measureReal_univ_eq_one,one_smul,eq,
    iteratedFDeriv_one_apply,iteratedFDeriv_two_apply]
  refine ⟨rfl,?_⟩
  have c : ContDiff ℝ 1 (fderiv ℝ t) := (t.smooth (n:=2)).fderiv_right (by norm_num)
  have hd := (((c.differentiable le_rfl k).hasFDerivAt).clm_apply
    (hasFDerivAt_const u.val k (𝕜 := ℝ)))
  have e : ⇑(first t u) = (fun p => fderiv ℝ t p u.val) := rfl
  change _ = fderiv ℝ (first t u) k u.val
  rw [e,hd.fderiv]
  simp

/-- Momentum-space source derivatives obtained from one straight link.
The common charge powers q and q² are restored below in the traces. -/
theorem uniform_link (g : ℝ) (hσ : 0<σ) (u : UnitVector Spatial) (k : Spatial) :
    (∫ z,twoBandFourierLinkKernel g σ (fun _ : Fin 1 => u) 0 (fun _ => 0) k z) =
      (first (hop g hσ) u k:ℂ) ∧
    (∫ z,twoBandFourierLinkKernel g σ (fun _ : Fin 2 => u) 0 (fun _ => 0) k z) =
      (first (first (hop g hσ) u) u k:ℂ) := by
  rw [twoBand_fourier_link_eq_gaussian_wilson_mark g hσ,
    twoBand_fourier_link_eq_gaussian_wilson_mark g hσ,
    (uniform_mark g hσ u k).1,(uniform_mark g hσ u k).2]
  exact ⟨rfl,rfl⟩

def mixedTrace (m v ξ η : ℝ) :=
  ((twoBandResolvent m v ξ * twoBandMix) * (twoBandResolvent m v η * twoBandMix)).trace

theorem mixed_trace (m v ξ η : ℝ) :
    mixedTrace m v ξ η =
      ((2*(v^2 - m^2 - ξ*η)/(twoBandInversionFactor m v ξ * twoBandInversionFactor m v η):ℝ):ℂ) := by
  have h : ((twoBandNumerator m v ξ * twoBandMix) * (twoBandNumerator m v η * twoBandMix)).trace =
      2*((v:ℂ)^2 - (m:ℂ)^2 - (ξ:ℂ)*η) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [twoBandNumerator,twoBandMix]
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold mixedTrace twoBandResolvent
  rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_smul,Matrix.trace_smul,h]
  push_cast
  simp only [smul_eq_mul,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- Same-band poles cancel after frequency integration. The remaining
Cauchy convolution has the full weight of both time orderings. -/
theorem mixed_frequency (hm : 0<m) (v ν : ℝ) :
    let E := twoBandGap m v
    (∫ ξ, (mixedTrace m v ξ (ξ+ν)).re) =
      -(2*π) * (4*E*m^2/E^2)/(ν^2+4*E^2) := by
  intro E
  have hp : 0<E := twoBand_gap_pos hm _
  let L := fun ξ : ℝ => 1/((ξ^2+E^2)*((ξ+ν)^2+E^2))
  have eq (ξ : ℝ) : (mixedTrace m v ξ (ξ+ν)).re =
      twoBandTraceFormula E 0 0 ξ (ξ+ν) - 4*m^2*L ξ := by
    rw [mixed_trace,Complex.ofReal_re]
    simp only [twoBandTraceFormula,twoBandInversionFactor,L,E,twoBand_gap_sq,zero_mul,
      add_zero,zero_pow (by decide : 2≠0),←add_assoc,div_eq_mul_inv]
    ring
  have hi := twoBand_onsite_trace_frequency hp ν
  have hc := twoBand_cauchy_convolution hp hp ν
  simp_rw [eq]
  rw [integral_sub hi.1 (show Integrable (fun ξ => 4*m^2*L ξ) from hc.1.const_mul _),
    hi.2, integral_const_mul]
  unfold L
  rw [hc.2,show (E+E)^2+ν^2=ν^2+4*E^2 by ring]
  field_simp
  ring

theorem direct_frequency (hm : 0<m) (v : ℝ) :
    (∫ ξ,(twoBandResolvent m v ξ * twoBandMix).trace.re) =
      2*π*occ m v := by
  have e (ξ : ℝ) : (twoBandResolvent m v ξ * twoBandMix).trace.re =
      2*v*(twoBandFrequencyBound (twoBandGap m v) ξ)^2 := by
    rw [twoBand_trace_contact,Complex.ofReal_re,twoBand_frequency_bound_sq,
      twoBand_gap_sq,twoBandInversionFactor,←add_assoc,div_eq_mul_inv]
  simp_rw [e]
  rw [integral_const_mul,(twoBand_frequency_integral (twoBand_gap_pos hm v)).2,occ]
  ring

variable (t : 𝓢(Spatial,ℝ)) (u : UnitVector Spatial)

/-- The spatial seagull and the current correlation use the same resolvent
and the same unit axis at zero spatial transfer. -/
def contactLoop (m q : ℝ) (p : ℝ × Spatial) : ℝ :=
  -q^2 * (first (first t u) u p.2 *
    (twoBandResolvent m (t p.2) p.1 * twoBandMix).trace.re)

def currentLoop (m q ν : ℝ) (p : ℝ × Spatial) : ℝ :=
  -q^2 * ((first t u p.2)^2 * (mixedTrace m (t p.2) p.1 (p.1+ν)).re)

theorem contact_occupied (m q : ℝ) (k : Spatial) :
    (twoBandProjector false m (t k) * uniformBandCurrent (q^2) (first (first t u) u k)).trace =
      ((-q^2 * (occ m (t k) * first (first t u) u k):ℝ):ℂ) := by
  rw [Matrix.trace,Fin.sum_univ_two]
  simp [twoBandProjector,uniformBandCurrent,occ]
  ring

theorem current_insertions (m q ν : ℝ) (p : ℝ × Spatial) :
    let J := uniformBandCurrent q (first t u p.2)
    let R := twoBandResolvent m (t p.2)
    ((R p.1 * J) * (R (p.1+ν) * J)).trace = -((currentLoop t u m q ν p : ℝ):ℂ) := by
  intro J R
  have hJ : J = ((q:ℂ) * (first t u p.2:ℂ)) • twoBandMix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,twoBandMix,uniformBandCurrent]
  rw [hJ,mul_smul_comm,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    trace_smul,trace_smul]
  change ((q:ℂ) * (first t u p.2:ℂ)) • (((q:ℂ) * (first t u p.2:ℂ)) • mixedTrace m (t p.2) p.1 (p.1+ν)) = _
  unfold currentLoop
  rw [mixed_trace,Complex.ofReal_re]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem contact_loop_int (hm : 0<m) (hσ : 0<σ) (g q : ℝ) :
    Integrable (contactLoop (hop g hσ) u m q) := by
  have h := twoBand_wilson_contact_integrable hm hσ g 0 0 (fun _ : Fin 2 => u) 0 (fun _ => 0)
  apply (h.re.const_mul (-q^2)).congr
  filter_upwards with p
  simp [(uniform_mark g hσ u _).2,contactLoop,hop_value]

theorem current_loop_int (hm : 0<m) (hσ : 0<σ) (g q ν : ℝ) :
    Integrable (currentLoop (hop g hσ) u m q ν) := by
  let f := first (hop g hσ) u
  have hi : Integrable (fun k => (f k)^2) := by
    simpa only [sq] using
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) f.hasTemperateGrowth f).integrable
  have h := twoBand_spatial_word_integrable hm g σ (fun i => if i=0 then 0 else ν)
    (fun _ => 0) (fun _ => twoBandMix) (fun _ => twoBand_mix_norm.le) _
    (Complex.ofRealCLM.integrable_comp hi) 0
  apply (h.re.const_mul (-q^2)).congr
  filter_upwards with p
  simp [twoBandOrderedProduct, currentLoop, mixedTrace, f, hop_value, -Complex.ofReal_pow]

theorem contact_integral (hm : 0<m) (hσ : 0<σ) (g q : ℝ) :
    (∫ p, contactLoop (hop g hσ) u m q p)/(2*π)^4 = seagull (hop g hσ) u m q := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (contact_loop_int u hm hσ g q),seagull,←integral_div,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  simp only [contactLoop,integral_const_mul,direct_frequency hm]
  field_simp

theorem current_integral (hm : 0<m) (hσ : 0<σ) (g q ν : ℝ) :
    (∫ p, currentLoop (hop g hσ) u m q ν p)/(2*π)^4 =
      ∫ s, 1/(ν^2+s) ∂pairMeasure (hop g hσ) u m q := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (current_loop_int u hm hσ g q ν),←integral_div,
    pair_integral _ _ _ hm (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with k
  have hp := twoBand_gap_pos hm (hop g hσ k)
  simp only [currentLoop,integral_const_mul,mixed_frequency hm,pairDensity,weight,excitation]
  field_simp


/-- The full continuum coefficient in the same charge and spatial unit direction.
The direct strand and the two-mark strand are combined only after establishing
absolute integrability of each separately. -/
theorem complete_response (hm : 0<m) (hσ : 0<σ) (g q ν : ℝ) :
    let t₀ := hop g hσ
    let ρ := pairMeasure t₀ u m q
    let C := contactLoop t₀ u m q
    let G := currentLoop t₀ u m q ν
    Integrable C ∧ Integrable G ∧
    (∫ p, C p)/(2*π)^4 = seagull t₀ u m q ∧
    (∫ p, G p)/(2*π)^4 = (∫ s,1/(ν^2+s) ∂ρ) ∧
    (∫ p, C p-G p)/(2*π)^4 = proper t₀ u m q (ν^2) ∧
    proper t₀ u m q (ν^2) = ν^2 * (∫ s,1/(s*(ν^2+s)) ∂ρ) := by
  intro t₀ ρ C G
  have hi : Integrable C := contact_loop_int u hm hσ g q
  have hj : Integrable G := current_loop_int u hm hσ g q ν
  have e : (∫ p,C p)/(2*π)^4 = _ := contact_integral u hm hσ g q
  have f : (∫ p,G p)/(2*π)^4 = _ := current_integral u hm hσ g q ν
  refine ⟨hi,hj,e,f,?_,ward _ _ _ hm (sq_nonneg ν)⟩
  rw [integral_sub hi hj,sub_div,e,f]
  rfl

end UV.SectorPlane.UniformOptical

import UV.GaussianDirectedE1Boundary

/-! The actual principal E1 branch jump at a negative real argument,
transported through both carrier characters before taking the regulator limit. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace UV

theorem complexExponentialIntegral_lower_minus_upper {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun ε : ℝ =>
      complexExponentialIntegral (-(d : ℂ) - (c * ε : ℝ) * I) -
        complexExponentialIntegral (-(d : ℂ) + (c * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * I)) := by
  have hp : Tendsto (fun ε : ℝ => -(d : ℂ) + (c * ε : ℝ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) + (c * ε : ℝ) * I) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => -(d : ℂ) - (c * ε : ℝ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(d : ℂ))) := by
    have h : Continuous (fun ε : ℝ => -(d : ℂ) - (c * ε : ℝ) * I) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hpw : Tendsto (fun ε : ℝ => -(d : ℂ) + (c * ε : ℝ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (-(d : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im,
      neg_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, zero_mul, add_zero, zero_add]
    positivity
  have hmw : Tendsto (fun ε : ℝ => -(d : ℂ) - (c * ε : ℝ) * I)
      (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (-(d : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hm, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im,
      neg_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, zero_mul, add_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hc hε0)
  have hlogp := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (show (-(d : ℂ)).re < 0 by simpa using neg_neg_of_pos hd)
    (by simp : (-(d : ℂ)).im = 0)).comp hpw
  have hlogm := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (show (-(d : ℂ)).re < 0 by simpa using neg_neg_of_pos hd)
    (by simp : (-(d : ℂ)).im = 0)).comp hmw
  have hep := ((tendsto_const_nhds (x := -(Real.eulerMascheroniConstant : ℂ))).sub hlogp).add
    (complexEin_entire.continuous.continuousAt.tendsto.comp hp)
  have hem := ((tendsto_const_nhds (x := -(Real.eulerMascheroniConstant : ℂ))).sub hlogm).add
    (complexEin_entire.continuous.continuousAt.tendsto.comp hm)
  convert hem.sub hep using 1
  congr 1
  ring

theorem complexExponentialIntegral_scaled_directed_jump {W d c η : ℝ}
    (hW : 0 < W) (hd : 0 < d) (hc : 0 < c) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ =>
      complexExponentialIntegral ((W : ℂ) * (-(d : ℂ) - (η * c * ε : ℝ) * I)) -
        complexExponentialIntegral ((W : ℂ) * (-(d : ℂ) + (η * c * ε : ℝ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * (η : ℂ) * I)) := by
  have h := complexExponentialIntegral_lower_minus_upper (mul_pos hW hd) (mul_pos hW hc)
  rcases sq_eq_one_iff.mp hη with he | he
  · subst η
    convert h using 1
    · funext ε
      congr 2 <;> push_cast <;> ring
    · congr 1
      push_cast
      ring
  · subst η
    convert h.neg using 1
    · funext ε
      rw [neg_sub]
      congr 2 <;> push_cast <;> ring
    · congr 1
      push_cast
      ring

theorem carrier_exponentialIntegral_scaled_directed_jump {W d c η : ℝ}
    (hW : 0 < W) (hd : 0 < d) (hc : 0 < c) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ =>
      Carrier.directedEmbedding
        (complexExponentialIntegral ((W : ℂ) * (-(d : ℂ) - (η * c * ε : ℝ) * I))) -
      Carrier.directedEmbedding
        (complexExponentialIntegral ((W : ℂ) * (-(d : ℂ) + (η * c * ε : ℝ) * I))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.carrierScalar ((2 * Real.pi * η : ℝ) : ℂ) *
        Carrier.directedEmbedding I)) := by
  have h := directedEmbedding_continuous.continuousAt.tendsto.comp
    (complexExponentialIntegral_scaled_directed_jump hW hd hc hη)
  simp only [Function.comp_def, map_sub] at h
  have he : Carrier.directedEmbedding (2 * Real.pi * (η : ℂ) * I) =
      Carrier.carrierScalar ((2 * Real.pi * η : ℝ) : ℂ) * Carrier.directedEmbedding I := by
    rw [map_mul]
    congr 1
    have hr : (2 : ℂ) * Real.pi * (η : ℂ) = ((2 * Real.pi * η : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hr]
    apply Prod.ext
    · rfl
    · exact Complex.conj_ofReal _
  rwa [he] at h

end UV

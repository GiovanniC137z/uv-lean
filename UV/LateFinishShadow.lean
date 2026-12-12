import UV.ContinueSpectrumFourier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Shadow spectral representation on the Euclidean axis. Differentiate
the difference of the two Cauchy transforms, whose derivative is absolutely
integrable, without differentiating either separate integral. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Filter Set UV.RevisionSpectrum
open scoped Topology

private def slope (M N a k : ℝ) :=
  -sin (k*a)*k*((k^2+M^2)⁻¹-(k^2+N^2)⁻¹)

private theorem cauchy_slope {a M N D : ℝ} (ha : 0<a) (hm : 0<M) (hn : 0<N)
    (hd : 0<D) (eqn : N^2=M^2+D) :
    (∫ k in Ioi 0,slope M N a k) = -π/2*(exp (-M*a)-exp (-N*a)) := by
  let F := fun t k => cos (k*t)*((k^2+M^2)⁻¹-(k^2+N^2)⁻¹)
  have hi (t) : IntegrableOn (F t) (Ioi 0) := by
    simp_rw [F,mul_sub]
    exact ((continueCauchyCos_integrable hm t).sub (continueCauchyCos_integrable hn t)).integrableOn
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=slope M N) (x₀:=a) (μ:=volume.restrict (Ioi 0))
    (bound:=fun k => (D/M)*(k^2+N^2)⁻¹)
    (show 0<(1:ℝ) by norm_num) (.of_forall fun t => (hi t).aestronglyMeasurable)
    (hi a) (Measurable.aestronglyMeasurable (by unfold slope; fun_prop)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk' : 0<k := hk
      intro t _
      have e : (k^2+M^2)⁻¹-(k^2+N^2)⁻¹=D*(k^2+M^2)⁻¹*(k^2+N^2)⁻¹ := by
        field_simp
        linarith
      unfold slope
      rw [e,norm_mul,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg hk'.le,
        Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hk'.le (abs_sin_le_one _))
        (by positivity : 0 ≤ D*(k^2+M^2)⁻¹*(k^2+N^2)⁻¹)).trans ?_
      field_simp
      nlinarith [sq_nonneg (k-M)]) (((continueCauchy_integrable hn).const_mul _).integrableOn) (by
      refine ae_of_all _ fun k t _ => ?_
      simpa [F,slope] using (((hasDerivAt_id' t).const_mul k).cos.mul_const
        ((k^2+M^2)⁻¹-(k^2+N^2)⁻¹)))
  have e : (fun t => ∫ k in Ioi 0,F t k) =ᶠ[𝓝 a]
      (fun t => π/(2*M)*exp (-M*t)) - (fun t => π/(2*N)*exp (-N*t)) := by
    filter_upwards [lt_mem_nhds ha] with t ht
    simp only [F,mul_sub,Pi.sub_apply]
    rw [integral_sub (continueCauchyCos_integrable hm t).integrableOn
      (continueCauchyCos_integrable hn t).integrableOn,continueCauchyCos_integral hm,
      continueCauchyCos_integral hn,abs_of_pos ht]
  have dh (m : ℝ) := (((hasDerivAt_id' a).const_mul (-m)).exp).const_mul (π/(2*m))
  have q := (d.2.congr_of_eventuallyEq e.symm).unique ((dh M).sub (dh N))
  exact q.trans (by field_simp; ring)

def shadowDensity (a m M s : ℝ) :=
  exp (a*M)*sin (a*√(s-(m^2+M^2)))/(π*(s-m^2))

/-- Real Euclidean signed spectral density for C_h=(1−F(D))/D, D=X+m²>0.
The scalar kernel is evaluated before any continuation to a sector boundary. -/
theorem shadow_density {a X m M : ℝ} (ha : 0<a) (hm : 0<M) (hd : 0<X+m^2) :
    IntegrableOn (fun s => shadowDensity a m M s/(X+s)) (Ioi (m^2+M^2)) ∧
    (∫ s in Ioi (m^2+M^2), shadowDensity a m M s/(X+s)) =
      (1-exp (-a*(√(X+m^2+M^2)-M)))/(X+m^2) := by
  let N := √(X+m^2+M^2)
  let D := X+m^2
  let b := m^2+M^2
  let g := fun s => shadowDensity a m M s/(X+s)
  have hn : 0<N := sqrt_pos_of_pos (by positivity)
  have eqn : N^2=M^2+D := (sq_sqrt (by positivity)).trans (add_comm _ _)
  have shift : (∫ k in Ioi 0,g (b+k)) = ∫ s in Ioi b,g s := by
    have e := (measurePreserving_add_left volume b).setIntegral_preimage_emb
      (Homeomorph.addLeft b).measurableEmbedding g (Ioi b)
    rw [show (fun y => b+y) ⁻¹' (Ioi b) = Ioi 0 by ext y; simp] at e
    exact e
  have val : (∫ s in Ioi b,g s) = (1-exp (-a*(N-M)))/D := by
    rw [←shift,←integral_comp_rpow_Ioi_of_pos (g:=fun k => g (b+k)) (show (0:ℝ)<2 by norm_num)]
    calc
      _ = ∫ k in Ioi 0, (-2*exp (a*M)/(π*D))*slope M N a k := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro k hk
        have hk' : 0<k := hk
        dsimp only [g,shadowDensity,b,slope]
        rw [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,add_sub_cancel_left,
          Real.sqrt_sq hk'.le,show m^2+M^2+k^2-m^2=k^2+M^2 by ring,
          show X+(m^2+M^2+k^2)=k^2+N^2 by rw [eqn]; unfold D; ring,
          smul_eq_mul,mul_comm a k]
        have hp : 0<D := hd
        have e : (k^2+M^2)⁻¹-(k^2+N^2)⁻¹=D*(k^2+M^2)⁻¹*(k^2+N^2)⁻¹ := by
          field_simp
          linarith
        rw [e]
        field_simp
      _ = _ := by
        rw [integral_const_mul,cauchy_slope ha hm hn hd eqn,
          show -a*(N-M)=a*M+ -N*a by ring,exp_add,show -M*a=-(a*M) by ring,Real.exp_neg]
        field_simp
  refine ⟨?_,val⟩
  have hmN : M<N := by nlinarith [show 0<D from hd]
  have he : 0 < (1-exp (-a*(N-M)))/D :=
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))) hd
  by_contra hu
  exact he.ne ((integral_undef hu).symm.trans val)

end UV.LateFinish

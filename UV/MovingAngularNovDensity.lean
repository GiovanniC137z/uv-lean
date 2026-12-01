import UV.MovingAngularNovGround
import UV.MovingAngularNovModes

/-! Fifth-half integrability of the intrinsic kernel of the actual charged
radial spectral heat series on a positive slab. -/
noncomputable section
open MeasureTheory Real Set Filter
open UV.CollarEigenmode UV.ChargedBridge
open scoped ENNReal BigOperators Topology ComplexConjugate
namespace UV.MovingChargedDepth

def chargedSpectralKernel {J : AngularCharge} (b : ChargedBasis J) (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑' i, exp (-T*b.energy i)*b.u i z.1*b.u i z.2

def intrinsicHeatDensity {J : AngularCharge} (b : ChargedBasis J) (T E₀ : ℝ)
    (u : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  exp (T*E₀)*chargedSpectralKernel b T z/(u z.1*u z.2)

private theorem cancel_ground (x y a : ℝ) (hx : 0<x) (hy : 0<y) :
    (x^2*y^2)*|a/(x*y)|^(5/2 : ℝ) =
      |a|^(5/2 : ℝ)*x^(-(1/2) : ℝ)*y^(-(1/2) : ℝ) := by
  have h (s : ℝ) (hs : 0<s) : s^(-(1/2) : ℝ) = s^2/s^(5/2 : ℝ) := by
    rw [←Real.rpow_natCast, ←Real.rpow_sub hs]
    norm_num
  rw [h x hx,h y hy,abs_div,abs_of_pos (mul_pos hx hy),Real.div_rpow (abs_nonneg _) (mul_pos hx hy).le,
    Real.mul_rpow hx.le hy.le]
  ring

set_option maxHeartbeats 600000 in
/-- The exact intrinsic spectral kernel e^(TE₀) K_T/(u⊗u) is in L^(5/2)
for π⊗π, where π=u²dr. All bounds come from the angular operator and its
positive normalized mode. -/
theorem intrinsic_heat_density_memLp (J : AngularCharge) (b : ChargedBasis J)
    {T E₀ : ℝ} (hT : 0<T) {u g : ℝ → ℝ}
    (H : NormalizedDirichletMode (3*angularScale J) E₀ u g)
    (hp : ∀ r ∈ Ioo 0 1, 0<u r) :
    MemLp (intrinsicHeatDensity b T E₀ u) (ENNReal.ofReal (5/2 : ℝ))
      ((radialLaw u).prod (radialLaw u)) := by
  classical
  let q := angularScale J
  have hq : 0<q := angularScale_pos J
  have scale : 3*q = |((J:ℤ):ℝ)| := by dsimp [q,angularScale]; ring
  have scale2 : (3*q)^2 = ((J:ℤ):ℝ)^2 := by rw [scale,sq_abs]
  have gap : (3*(q/2))^2 < ((J:ℤ):ℝ)^2 := by nlinarith only [scale2,sq_pos_of_pos hq]
  obtain ⟨C,hC,cap⟩ := charged_heat_agmon J b hT (half_pos hq) gap
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let m := μ.prod μ
  let d := fun r => ENNReal.ofReal (u r^2)
  let D := fun z : ℝ × ℝ => d z.1*d z.2
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioo (0:ℝ) 1 := by
    change ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem measurableSet_Ioo
  have hinside : ∀ᵐ z ∂m, z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hμ)
  have hu : AEStronglyMeasurable u μ := ((H.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hd : AEMeasurable d μ := (hu.aemeasurable.pow_const 2).ennreal_ofReal
  have eqm : (radialLaw u).prod (radialLaw u) = m.withDensity D := prod_withDensity₀ hd hd
  have hD : AEMeasurable D m := (hd.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hd.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hfin : ∀ᵐ z ∂m, D z < ⊤ := ae_of_all _ fun z => ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  letI : Countable b.index := countable_univ_iff.mp ((basis_square_trace J b).1.countable_support.mono
    (fun i _ => by
      have hE : 0 < b.energy i := (by positivity : 0<2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor
      exact (pow_pos (inv_pos.mpr hE) 2).ne'))
  let term := fun (i : b.index) (z : ℝ × ℝ) => exp (-T*b.energy i)*b.u i z.1*b.u i z.2
  have hmode (i : b.index) : AEStronglyMeasurable (b.u i) μ :=
    ((b.classicalMode i).cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hterm (i) : AEStronglyMeasurable (term i) m :=
    (aestronglyMeasurable_const.mul (hmode i).comp_fst).mul (hmode i).comp_snd
  have hk : AEStronglyMeasurable (chargedSpectralKernel b T) m := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset b.index))
      (f := fun s z => ∑ i ∈ s, term i z) (fun s => s.aestronglyMeasurable_fun_sum (fun i _ => hterm i))
    filter_upwards [hinside] with z hz
    have hs := (cap z.1 ⟨hz.1.1,hz.1.2.le⟩ z.2 ⟨hz.2.1,hz.2.2.le⟩).1
    exact hs.of_abs.hasSum
  have hkden : AEStronglyMeasurable (intrinsicHeatDensity b T E₀ u) m :=
    ((aestronglyMeasurable_const.mul hk).aemeasurable.div
      (hu.comp_fst.mul hu.comp_snd).aemeasurable).aestronglyMeasurable
  rw [eqm]
  apply (integrable_norm_rpow_iff (hkden.mono_ac (withDensity_absolutelyContinuous _ _))
    (by norm_num) (by simp)).mp
  apply (integrable_withDensity_iff_integrable_smul₀' hD hfin).mpr
  let φ := fun r : ℝ => exp (-(5*q/4)/r^3)*u r^(-(1/2) : ℝ)
  have hi : Integrable φ μ := ground_heat_endpoint_integrable hq H hp
  let A := exp (T*E₀)*C
  have hA : 0 ≤ A := mul_nonneg (exp_pos _).le hC
  have meas := (hD.ennreal_toReal.aestronglyMeasurable).smul
    (hkden.norm.aemeasurable.pow_const (ENNReal.ofReal (5/2 : ℝ)).toReal).aestronglyMeasurable
  apply ((hi.mul_prod hi).const_mul (A^(5/2 : ℝ))).mono' meas
  filter_upwards [hinside] with z hz
  obtain ⟨hr,hs⟩ := hz
  let U := u z.1
  let V := u z.2
  have hU : 0<U := hp _ hr
  have hV : 0<V := hp _ hs
  have Hk := cap z.1 ⟨hr.1,hr.2.le⟩ z.2 ⟨hs.1,hs.2.le⟩
  have kbound : |chargedSpectralKernel b T z| ≤ C*exp (-(q/2)/z.1^3-(q/2)/z.2^3) :=
    (norm_tsum_le_tsum_norm (f := fun i => term i z) (by simpa only [Real.norm_eq_abs] using Hk.1)).trans Hk.2
  simp only [D,d,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (5/2 : ℝ)),Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _))]
  change (U^2*V^2)*|exp (T*E₀)*chargedSpectralKernel b T z/(U*V)|^(5/2 : ℝ) ≤ _
  rw [cancel_ground U V _ hU hV,abs_mul,abs_of_pos (exp_pos _)]
  have kp := Real.rpow_le_rpow
    (mul_nonneg (exp_pos (T*E₀)).le (abs_nonneg _))
    (mul_le_mul_of_nonneg_left kbound (exp_pos (T*E₀)).le) (by norm_num : 0≤(5/2 : ℝ))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kp (Real.rpow_nonneg hU.le _))
    (Real.rpow_nonneg hV.le _)).trans_eq
  change (exp (T*E₀)*(C*exp _))^(5/2 : ℝ)*U^(-(1/2):ℝ)*V^(-(1/2):ℝ) = A^(5/2 : ℝ)*(φ z.1*φ z.2)
  rw [←mul_assoc,Real.mul_rpow hA (exp_pos _).le,← Real.exp_mul]
  have split : (-(q/2)/z.1^3-(q/2)/z.2^3)*(5/2) = -(5*q/4)/z.1^3 + (-(5*q/4)/z.2^3) := by ring
  rw [split,Real.exp_add]; dsimp [A,U,V,φ]; ring

/-- Uniform L² boundary bound under the endpoint law of the actual
spectral kernel. The law identification and the sixth moment of the
chosen path majorant are the stochastic inputs. The constant is
independent of the boundary states, the sample space and the majorant. -/
theorem intrinsic_slab_boundary_bound (J : AngularCharge) (b : ChargedBasis J) {T E₀ : ℝ}
    (hT : 0<T) {u g : ℝ → ℝ} (H : NormalizedDirichletMode (3*angularScale J) E₀ u g)
    (hp : ∀ r ∈ Ioo 0 1, 0<u r) :
    ∃ C : ℝ, 0≤C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ × ℝ),
      MeasurePreserving Z P (((radialLaw u).prod (radialLaw u)).withDensity
        (fun z => ENNReal.ofReal (intrinsicHeatDensity b T E₀ u z))) →
      ∀ v w : ℝ → ℂ, MemLp v 2 (volume.restrict (Ioc 0 1)) →
        MemLp w 2 (volume.restrict (Ioc 0 1)) → ∀ G : Ω → ℂ, MemLp G (ENNReal.ofReal (6 : ℝ)) P →
        let E := fun z : ℝ × ℝ => (v z.1/(u z.1 : ℂ))*conj (w z.2/(u z.2 : ℂ))
        MemLp (E ∘ Z) (ENNReal.ofReal (6/5 : ℝ)) P ∧ Integrable (fun ω => E (Z ω)*G ω) P ∧
        (∫ ω, ‖E (Z ω)*G ω‖ ∂P) ≤ C*sqrt (∫ t in Ioc 0 1, ‖v t‖^2)*
          sqrt (∫ t in Ioc 0 1, ‖w t‖^2)*(∫ ω, ‖G ω‖^(6 : ℝ) ∂P)^(1/6 : ℝ) := by
  let μ := (radialLaw u).prod (radialLaw u)
  let f := intrinsicHeatDensity b T E₀ u
  have hi := intrinsic_heat_density_memLp J b hT H hp
  let k := fun z => max 0 (hi.aestronglyMeasurable.mk f z)
  have hk : Measurable k := measurable_const.max hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hkpos (z) : 0≤k z := le_max_left _ _
  have hkq : MemLp k (ENNReal.ofReal (5/2 : ℝ)) μ := by
    apply hi.of_le hk.aestronglyMeasurable
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with z he
    change |k z| ≤ |f z|
    rw [abs_of_nonneg (hkpos z)]
    change max 0 _ ≤ |f z|
    rw [← he]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have eqm : μ.withDensity (fun z => ENNReal.ofReal (f z)) =
      μ.withDensity (fun z => ENNReal.ofReal (k z)) := by
    apply withDensity_congr_ae
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with z he
    simp only [k,ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le,max_eq_right]
    exact congrArg ENNReal.ofReal he
  refine ⟨(∫ z, k z^(5/2 : ℝ) ∂μ)^(1/3 : ℝ),Real.rpow_nonneg
    (integral_nonneg fun z => Real.rpow_nonneg (hkpos z) _) _,?_⟩
  intro Ω _ P Z hZ v w hv hw G hG
  exact radial_boundary_majorant P H.cont hp v w hv hw hk hkpos hkq
    ⟨hZ.measurable,hZ.map_eq.trans eqm⟩ G hG

end UV.MovingChargedDepth

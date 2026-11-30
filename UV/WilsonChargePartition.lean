import UV.WilsonChargeVacuum
import UV.WilsonChargeMeasured

/-! The trace-restored compact Wilson vacuum and its positive partition,
under a joint probability law for geometry and measured interval phases. -/
noncomputable section
namespace UV.WilsonCharge
open Complex Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate Topology
private abbrev M := normalizedTorusVolume

private theorem arg_phase {z : ℂ} (unit : ‖z‖=1) : phaseMark 0 1 (-z.arg)=z := by
  change (-I*((-z.arg:ℝ):ℂ))^0*Complex.exp ((1:ℂ)*(-I*((-z.arg:ℝ):ℂ)))=z
  simpa [unit,mul_comm I] using norm_mul_exp_arg_mul_I z

/-- Choose a bounded argument for each forward phase and transport its
negative for the reverse phase. No moment condition on the original
unwrapped interval is needed for the undifferentiated determinant. -/
theorem bounded_phase_lift (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j,Measurable (F j true)) (unit : ∀ j x,‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    ∃ Y : Fin 4→Bool→Torus→ℝ, (∀ j b, Measurable (Y j b)) ∧
      (∀ j b (n : ℕ),MemLp (fun x => |Y j b x|^n) 2 M) ∧
      (∀ j x,Y j false x= -Y j true (x-wilsonAxisDisplacement j (h j))) ∧
      (fun j b x => phaseMark 0 1 (Y j b x))=F := by
  let Y (j : Fin 4) (b : Bool) (x : Torus) : ℝ := if b then -(F j true x).arg
    else (F j true (x-wilsonAxisDisplacement j (h j))).arg
  have hy (j b) : Measurable (Y j b) := by
    cases b
    · exact ((hF j).comp (measurable_id.sub_const _)).carg
    · exact (hF j).carg.neg
  have moments (j b) (n : ℕ) : MemLp (fun x => |Y j b x|^n) 2 M := by
    apply MemLp.of_bound (((hy j b).abs.pow_const n).aestronglyMeasurable) (Real.pi^n)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    cases b <;> simp [Y,Complex.abs_arg_le_pi]
  have reverse (j x) : Y j false x= -Y j true (x-wilsonAxisDisplacement j (h j)) := by simp [Y]
  have phase (j b x) : phaseMark 0 1 (Y j b x)=F j b x := by
    cases b
    · rw [reverse,←phase_mark_zero_conj,rev]
      exact congrArg conj (arg_phase (unit j _))
    · exact arg_phase (unit j x)
  have lift_eq : (fun j b x => phaseMark 0 1 (Y j b x))=F := funext fun j => funext fun b => funext (phase j b)
  exact ⟨Y,hy,moments,reverse,lift_eq⟩

/-- Cutoff removal uses only the two oriented unit phases. A bounded
argument of the forward phase supplies an L² representative at fixed
charge, while the backward argument is taken along the reversed hop. -/
theorem measured_weight_limit {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (h : Fin 4→ℝ) (hh : ∀ j,h j∈Set.Icc (1:ℝ) 2) (F : Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j, Measurable (F j true)) (unit : ∀ j x, ‖F j true x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    ∃ W : ℝ, Tendsto (fun s => sampleWeight s m w g h F) atTop (𝓝 (W:ℂ)) ∧
      weightLower m w≤W ∧ W≤weightUpper m w ∧ ∀ s,
      (sampleWeight s m w g h F).im=0 ∧ weightLower m w≤(sampleWeight s m w g h F).re ∧
      (sampleWeight s m w g h F).re≤weightUpper m w := by
  obtain ⟨Y,hy,moments,reverse,lift_eq⟩ := bounded_phase_lift h F hF unit rev
  obtain ⟨W,hW,hl,hu⟩ := physical_full_positive hm hw hg h hy moments reverse hh 1
  refine ⟨W,?_,hl,hu,?_⟩
  · apply hW.congr
    intro s
    rw [sampleWeight,←lift_eq,sample_section_mark]
  · intro s
    simp only [sampleWeight,←lift_eq,sample_section_mark (fun k : s => k.val) m w h hy moments 1]
    exact physical_cutoff_sandwich (fun k : s => k.val) Subtype.val_injective hm hw hg h hy moments reverse hh 1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The geometry and photon field may be dependent. Every finite cutoff
has measurable weight and the actual cutoff limit has a positive finite
normalization under their joint probability law. -/
theorem measured_partition {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω→Fin 4→ℝ)
    (hh : ∀ j,Measurable (fun y => h y j)) (supp : ∀ y j,h y j∈Set.Icc (1:ℝ) 2)
    (F : Ω→Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j b, Measurable (fun p : Ω×Torus => F p.1 j b p.2))
    (unit : ∀ y j x, ‖F y j true x‖=1)
    (rev : ∀ y j x,F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (h y j)))) :
    ∃ W : Ω→ℝ, (∀ y,Tendsto (fun s => sampleWeight s m w g (h y) (F y)) atTop (𝓝 (W y:ℂ))) ∧
      Measurable W ∧ Integrable W μ ∧ (∀ y, weightLower m w≤W y ∧ W y≤weightUpper m w) ∧
      weightLower m w ≤ ∫ y,W y ∂μ ∧ (∫ y,W y ∂μ)≤weightUpper m w ∧ 0<∫ y,W y ∂μ ∧
      Tendsto (fun s => ∫ y, (sampleWeight s m w g (h y) (F y)).re ∂μ) atTop (𝓝 (∫ y,W y ∂μ)) := by
  have data (y : Ω) := measured_weight_limit hm hw hg (h y) (supp y) (F y)
    (fun j => (hF j true).comp (measurable_const.prodMk measurable_id)) (unit y) (rev y)
  choose W ht hL hU finite using data
  have hW : Measurable W := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset TorusMode))
      (fun s => Complex.continuous_re.measurable.comp (sample_weight_measurable s m w g hh hF))
    apply tendsto_pi_nhds.mpr
    intro y
    exact Complex.continuous_re.continuousAt.tendsto.comp (ht y)
  have hI : Integrable W μ := Integrable.of_bound hW.aestronglyMeasurable (weightUpper m w)
    (.of_forall fun y => by rw [Real.norm_of_nonneg ((weight_lower_pos m w).le.trans (hL y))]; exact hU y)
  have lower : weightLower m w ≤ ∫ y,W y ∂μ := by
    simpa using integral_mono (integrable_const (μ:=μ) (weightLower m w)) hI hL
  have upper : (∫ y,W y ∂μ)≤weightUpper m w := by
    simpa using integral_mono hI (integrable_const (μ:=μ) (weightUpper m w)) hU
  refine ⟨W,ht,hW,hI,fun y => ⟨hL y,hU y⟩,lower,upper,(weight_lower_pos m w).trans_le lower,?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => weightUpper m w)
    (.of_forall fun s => (Complex.continuous_re.measurable.comp (sample_weight_measurable s m w g hh hF)).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun y => ?_) (integrable_const _) (.of_forall fun y =>
      Complex.continuous_re.continuousAt.tendsto.comp (ht y))
  change ‖(sampleWeight s m w g (h y) (F y)).re‖≤weightUpper m w
  rw [Real.norm_of_nonneg ((weight_lower_pos m w).le.trans (finite y s).2.1)]
  exact (finite y s).2.2

end UV.WilsonCharge

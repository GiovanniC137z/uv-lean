import UV.WilsonChargeOpenJetsPaths
import UV.WilsonPhotonMarkBudget
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Shared-law domination of the absolute open Fourier-spin path mass. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal

private def openScale (K : ℝ) (X : Fin 4→Bool→Torus→ℝ) (marks : List ℕ) :=
  1+∑ j∈marks.toFinset,K*markSize X j

private theorem openScale_pos {K : ℝ} (hK : 0≤K) (X : Fin 4→Bool→Torus→ℝ) (marks : List ℕ) :
    0≤openScale K X marks :=
  add_nonneg zero_le_one (sum_nonneg fun j _ => mul_nonneg hK (mark_size_pos X j))

private theorem openScale_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω→Fin 4→Bool→Torus→ℝ}
    (joint : ∀ j b (n : ℕ), MemLp (fun t : Ω×Torus => |X t.1 j b t.2|^n) 2 (μ.prod normalizedTorusVolume))
    {K : ℝ} (hK : 0≤K) (marks : List ℕ) :
    MemLp (fun y => openScale K (X y) marks^marks.length) 2 μ := by
  let S := fun y => openScale K (X y) marks
  have mem (n : ℕ) : MemLp S n μ := (memLp_const (1:ℝ)).add
    (memLp_finset_sum marks.toFinset (fun j _ => (mixed_spatial_budget joint j n).const_mul K))
  have sp (y : Ω) : 0≤S y := openScale_pos hK _ _
  have ms := (continuous_id.pow marks.length).comp_aestronglyMeasurable (mem 2).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq ms).mpr ?_
  simpa only [id_eq,←pow_mul,Real.norm_eq_abs,abs_of_nonneg (sp _)] using
    (mem (marks.length*2)).integrable_norm_pow'

private theorem list_product_bound (f : ℕ→ℝ) (pos : ∀ j,0≤f j) {C : ℝ} (hc : 0≤C)
    (l : List ℕ) (bound : ∀ j∈l,f j≤C) : (l.map f).prod≤C^l.length := by
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (bound j List.mem_cons_self) (ih (fun k hk => bound k (List.mem_cons_of_mem _ hk)))
      (List.prod_nonneg (by
        intro z hz
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
        exact pos k)) hc

/-- Under one common prepared geometry and photon law, every real charge
has the same integrable dominating function for all intermediate momenta of
a fixed open word. The observable can be any square-integrable readout of
that same sample, including a correlated finite projected photon word. -/
theorem prepared_open_path_domination {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t))
    (v : ChargedSpace) (marks : List ℕ) (f : PreparedSample→ℂ)
    (hf : MemLp f 2 (((normalizedReturn d).prod η).prod ν)) :
    let μ := ((normalizedReturn d).prod η).prod ν
    ∃ majorant : PreparedSample→ℝ, Integrable majorant μ ∧
      ∀ᵐ y ∂μ, let X := preparedInterval Z y
        let h := fun j => (y.1.2 j : ℝ)
        ∃ (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),
          MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume),
          ∀ e i, let A := openHopMark (m:=m) (w:=w) h meas mom
            let R := openRelativeInverse (m:=m) (w:=w) h meas mom e
            let D := principalDivision hm hw
            ‖f y‖*(∑' q,‖openPathWeight (fun j => openEntry (-R*A j e)) ((R*D) v) marks i q‖)≤majorant y := by
  intro μ
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  obtain ⟨C,hC,bound⟩ := mark_norm_budget m w 1
  have ir : 0 ≤ inverseBound m w := by unfold inverseBound; positivity
  let K := inverseBound m w*C
  have hK : 0≤K := mul_nonneg ir hC
  obtain ⟨joint,moments⟩ := prepared_spatial_moments hd η hZ marg
  let budget := fun y => openScale K (preparedInterval Z y) marks^marks.length*(m⁻¹*‖v‖)
  have mb : MemLp budget 2 μ := (openScale_mem joint hK marks).mul_const _
  refine ⟨fun y => ‖f y‖*budget y,hf.norm.integrable_mul mb,?_⟩
  filter_upwards [moments] with y mom
  let X := preparedInterval Z y
  let h := fun j => (y.1.2 j : ℝ)
  have hh (j) : h j∈Set.Icc (1:ℝ) 2 := (y.1.2 j).property
  let meas (j b) : Measurable (X j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  have rev (j x) : X j false x= -X j true (x-wilsonAxisDisplacement j (h j)) := by
    simp [X,h,preparedInterval,preparedSlot]
  refine ⟨meas,mom,?_⟩
  intro e i A R D
  let a := fun n => undressedMark (m:=m) (w:=w) h meas mom n e
  have ra := open_inverse_uniform hm hw h (fun j => (hh j).1) meas mom rev e
  have ba (j : ℕ) : ‖a j‖≤C*markSize X j := by
    have est := (le_max_right ‖chargeTraceMark m w 1 h X j e‖ ‖chargeKernelMark m w 1 h meas mom j e‖).trans
      (bound h hh meas mom j e)
    simpa only [chargeKernelMark,Complex.ofReal_one,one_smul,a,undressedMark] using est
  have cap (j) (hj : j∈marks) : ‖R‖*‖a j‖≤openScale K X marks := by
    apply (mul_le_mul ra (ba j) (norm_nonneg _) ir).trans
    rw [←mul_assoc]
    apply (single_le_sum (f:=fun t => K*markSize X t) (fun t _ => mul_nonneg hK (mark_size_pos X t))
      (List.mem_toFinset.mpr hj)).trans
    exact le_add_of_nonneg_left zero_le_one
  have pb := list_product_bound _ (fun j => mul_nonneg (norm_nonneg R) (norm_nonneg (a j)))
    (openScale_pos hK X marks) marks cap
  have src := (R*D).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (ordered_open_propagator hm hw h (fun j => (hh j).1) meas mom rev e).2.2.1 (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left ((open_path_mass_budget R a ((R*D) v) marks i).trans
    (mul_le_mul pb src (norm_nonneg _) (pow_nonneg (openScale_pos hK X marks) _))) (norm_nonneg _)

end UV.WilsonCharge

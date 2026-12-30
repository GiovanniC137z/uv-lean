import UV.ContinueNetworkSchwinger
import UV.ContinueNetworkTonelli

/-! Product powers in a positive duration cube, including their exact mass. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

def box (n : ℕ) (d : ℝ) : Set (Fin (n+1) → ℝ) := univ.pi fun _ => Ioo 0 d

theorem mem_box {d : ℝ} {u : Fin (n+1) → ℝ} :
    u ∈ box n d ↔ ∀ i,0<u i ∧ u i<d := mem_univ_pi

theorem box_meas (n : ℕ) (d : ℝ) : MeasurableSet (box n d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem box_mono {a b : ℝ} (ha : a≤b) : box n a ⊆ box n b :=
  fun _ h => mem_box.mpr fun i => ⟨(mem_box.mp h i).1, (mem_box.mp h i).2.trans_le ha⟩

theorem duration_bound {d : ℝ} {u : Fin (n+1) → ℝ} (hu : u∈box n d) :
    ∑ i,u i ≤ ((n:ℝ)+1)*d := by
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (mem_box.mp hu i).2.le))

def power (β u : Fin (n+1) → ℝ) := ∏ i, ENNReal.ofReal ((u i)^(β i-1))

theorem power_meas (β : Fin (n+1) → ℝ) : Measurable (power β) :=
  Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).pow_const _).ennreal_ofReal

theorem power_mass {d : ℝ} (hd : 0<d) {β : Fin (n+1) → ℝ} (hβ : ∀ i,0<β i) :
    (∫⁻ u in box n d,power β u) = ENNReal.ofReal (d^(∑ i,β i)/(∏ i,β i)) := by
  let f := fun i (x : ℝ) => ENNReal.ofReal (x^(β i-1))
  have h : ∀ i,Measurable (f i) := fun i => (measurable_id.pow_const _).ennreal_ofReal
  unfold power
  rw [box,volume_pi,Measure.restrict_pi_pi,network_lintegral_fintype_prod _ f h]
  have H (i) : (∫⁻ x in Ioo 0 d, f i x) = ENNReal.ofReal (d^(β i)/β i) :=
    (directionalEndpointMass_eq hd).trans (if_pos (hβ i))
  simp_rw [H]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (rpow_nonneg hd.le _) (hβ i).le),
    Finset.prod_div_distrib, rpow_sum_of_pos hd]

def model (β : Fin (n+1) → ℝ) (b : ℝ) (u : Fin (n+1) → ℝ) :=
  ENNReal.ofReal ((∑ i,u i)^(-b))*power β u

theorem model_meas (β : Fin (n+1) → ℝ) (b : ℝ) : Measurable (model β b) :=
  (show Measurable (fun u : Fin (n+1) → ℝ => (∑ i,u i)^(-b)) by fun_prop).ennreal_ofReal.mul
    (power_meas β)

end UV.DurationCorner

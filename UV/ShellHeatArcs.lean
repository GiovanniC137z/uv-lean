import UV.ShellHeatLower
import UV.ShellHeatUpper
noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n j : ℕ} (K : Neumann n) (i : Fin n) {s u : ℝ}

def arcs (j : ℕ) (s u : ℝ) := M K i j (s*u) (s*(1-u)) / h u
def traceCost (j : ℕ) (s : ℝ) := ∫ u in Ioo (0:ℝ) 1, arcs K i j s u

theorem arcs_meas (j : ℕ) : Measurable (Function.uncurry (arcs K i j)) := by
  have hm := (M_meas K i j).comp (show Measurable
    (fun x : ℝ × ℝ => (x.1*x.2,x.1*(1-x.2))) by fun_prop)
  exact hm.div (show Measurable (fun x : ℝ × ℝ => h x.2) by unfold h; fun_prop)

theorem trace_meas (j : ℕ) : Measurable (traceCost K i j) :=
  (arcs_meas K i j).stronglyMeasurable.integral_prod_right'.measurable

theorem arcs_pos (j : ℕ) (hs : 0 < s) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ arcs K i j s u :=
  div_nonneg (M_pos K i (mul_pos hs hu.1) (mul_pos hs (sub_pos.mpr hu.2))) (hpos hu).le

theorem trace_pos (j : ℕ) (hs : 0 < s) : 0 ≤ traceCost K i j s :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu => arcs_pos K i j hs hu)

theorem fraction_upper (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ s > 0, ∀ u ∈ Ioo (0:ℝ) 1,
      arcs K i j s u ≤ C*(1+s^(-N n))*s^j := by
  obtain ⟨C,hC,hb⟩ := M_upper K i j
  refine ⟨C,hC,?_⟩
  intro s hs u hu
  rw [arcs,div_le_iff₀ (hpos hu)]
  exact (hb s hs u hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (hpos hu).le (hle hu) hj.ne') (by positivity))

theorem arcs_int (hj : 0 < j) (hs : 0 < s) : IntegrableOn (arcs K i j s) (Ioo 0 1) := by
  obtain ⟨C,_,hc⟩ := fraction_upper K i hj
  have hm : Measurable (arcs K i j s) :=
    (arcs_meas K i j).comp ((measurable_const (a:=s)).prodMk measurable_id)
  refine (integrableOn_const (s:=Ioo (0:ℝ) 1) (C:=C*(1+s^(-N n))*s^j)
    (by simp [Real.volume_Ioo])).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (arcs_pos K i j hs hu)]
  exact hc s hs u hu

theorem trace_upper (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ s > 0, traceCost K i j s ≤ C*(1+s^(-N n))*s^j := by
  obtain ⟨C,hc,hub⟩ := fraction_upper K i hj
  refine ⟨C,hc,?_⟩
  intro s hs
  have he := integral_mono_ae (arcs_int K i hj hs)
    (integrableOn_const (s:=Ioo (0:ℝ) 1) (C:=C*(1+s^(-N n))*s^j) (by simp [Real.volume_Ioo]))
    ((ae_restrict_mem measurableSet_Ioo).mono (fun u hu => hub _ hs u hu))
  simpa [traceCost,setIntegral_const,volume_real_Ioo] using he

theorem trace_lower (hj : 0 < j) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioc (0:ℝ) 1, c*s^(-N n)*s^j ≤ traceCost K i j s := by
  obtain ⟨c,hc,hl⟩ := M_lower K i j
  refine ⟨c/3,by positivity,?_⟩
  intro s hs
  let R := Ioo (1/3:ℝ) (2/3)
  have hi := arcs_int K i hj hs.1
  have hr : R ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  refine le_trans ?_ (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioo).mono
    (fun u hu => arcs_pos K i j hs.1 hu)) (ae_of_all _ hr))
  have hb : ∀ u ∈ R, c*s^(-N n)*s^j ≤ arcs K i j s u := by
    intro u hu
    rw [arcs, le_div_iff₀ (hpos (hr hu))]
    have h₁ := hs.1
    exact (mul_le_of_le_one_right (by positivity) (hle (hr hu))).trans
      (hl s hs u ⟨hu.1.le,hu.2.le⟩)
  have he := setIntegral_mono_on (integrableOn_const (C:=c*s^(-N n)*s^j) (by unfold R; simp [Real.volume_Ioo]))
    (hi.mono_set hr) measurableSet_Ioo hb
  refine le_trans (le_of_eq ?_) he
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,max_eq_left (by norm_num)]
  ring

end UV.ShellHeat

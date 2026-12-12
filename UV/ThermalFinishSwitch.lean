import UV.ThermalFinishRouting
import UV.ContinueOrderedTorusSwitch
import UV.ThermalFinishWick

/-! The eliminated time frequency uses the same angular density as all
independent transfers. Its argument may be a function of all momenta.
The other switching factors have total mass one at every hopping count. -/
noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace UV.SectorPlane.Instantaneous

structure Profile where
  φ : ℝ → ℝ
  support : HasCompactSupport φ
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  nonzero : ∃ x, φ x ≠ 0

namespace Profile

variable (P : Profile)

def time := orderedTimeSwitch P.φ
def freq := orderedAngularSwitchDensity P.φ

theorem time_meas : Measurable P.time := by
  have h : Measurable (fun z : ℝ × ℝ => P.φ (z.2+z.1)*P.φ z.2) :=
    (P.smooth.continuous.measurable.comp (measurable_snd.add measurable_fst)).mul
      (P.smooth.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable.div_const _

theorem time_bound (t) : |P.time t| ≤ 1 := by
  have h := (ordered_torus_switch_probability P.φ P.support P.smooth P.nonneg P.nonzero).2.2.2 t
  exact (abs_of_nonneg h.1).trans_le h.2.1

theorem freq_meas : Measurable P.freq :=
  (ordered_torus_angular_switch P.φ P.support P.smooth P.nonneg P.nonzero).1.measurable

def cost := (ordered_torus_angular_switch P.φ P.support P.smooth P.nonneg P.nonzero).2.2.2.1.choose

theorem freq_bounds (t) : 0 ≤ P.freq t ∧ P.freq t ≤ P.cost :=
  (ordered_torus_angular_switch P.φ P.support P.smooth P.nonneg P.nonzero).2.2.2.1.choose_spec t

theorem cost_nonneg : 0 ≤ P.cost := (P.freq_bounds 0).1.trans (P.freq_bounds 0).2

def packet {k : ℕ} (s : Switches k) := ∏ i, P.freq (s i)

theorem packet_nonneg {k : ℕ} (s : Switches k) : 0 ≤ P.packet s :=
  Finset.prod_nonneg fun i _ => (P.freq_bounds (s i)).1

theorem packet_meas (k : ℕ) : Measurable (fun s : Switches k => P.packet s) :=
  Finset.measurable_prod _ fun i _ => P.freq_meas.comp (measurable_pi_apply i)

theorem packet_mass (k : ℕ) : Integrable (fun s : Switches k => P.packet s) ∧
    (∫ s : Switches k, P.packet s) = 1 := by
  obtain ⟨_,hi,h1,_⟩ := ordered_torus_angular_switch P.φ P.support P.smooth P.nonneg P.nonzero
  exact ⟨Integrable.fintype_prod fun _ => hi,by simp [packet,integral_fintype_prod_volume_eq_prod,freq,h1]⟩

end Profile

theorem integrate_slices {U Z : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    {μ : Measure U} [SFinite μ] {ν : Measure Z} [SFinite ν] {F : U × Z → ℂ} {K : U → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hK : Integrable K μ)
    (hf : ∀ u, Integrable (fun z => F (u,z)) ν ∧ (∫ z, ‖F (u,z)‖ ∂ν) ≤ K u) :
    Integrable F (μ.prod ν) ∧ (∫ z, ‖F z‖ ∂μ.prod ν) ≤ ∫ u, K u ∂μ := by
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hF).mpr
    refine ⟨ae_of_all _ (fun u => (hf u).1),?_⟩
    apply hK.mono' hF.norm.integral_prod_right'
    filter_upwards with u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hf u).2
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  exact integral_mono hi.integral_norm_prod_left hK (fun u => (hf u).2)

variable {J V X : Type*} [Fintype J] [Fintype V] {n k M : ℕ} {N : V → ℕ}
    {kind : Fin n ⊕ J → OrderedPhotonKind} {m : ℝ}

def switchedMeasure (J V : Type*) [Fintype J] [Fintype V] (k : ℕ) :=
  (volume : Measure (Switches k)).prod (graphMeasure J V)

instance (J V : Type*) [Fintype J] [Fintype V] (k : ℕ) : SigmaFinite (switchedMeasure J V k) := by
  unfold switchedMeasure; infer_instance

def Routed.switched (D : Routed kind X m M N k) (P : Profile) (δ : Fin 3 → ℝ) (κ g : ℝ) (r : Depth)
    (z : Switches k × Modes J V) :=
  ((P.freq (D.eliminated z) * P.packet z.1:ℝ):ℂ) * D.graph δ κ g r z.1 z.2

theorem Routed.switched_meas {Y : Type*} [MeasurableSpace Y] (D : Routed kind X m M N k)
    (P : Profile) (δ : Fin 3 → ℝ) (κ g : ℝ) (hm : 0<m) {r : Y → Depth} (hr : Measurable r)
    {z : Y → Switches k × Modes J V} (hz : Measurable z) :
    Measurable (fun y => D.switched P δ κ g (r y) (z y)) :=
  (Complex.continuous_ofReal.measurable.comp
    ((P.freq_meas.comp (D.solved.comp hz)).mul ((P.packet_meas k).comp hz.fst))).mul
      (D.measurable hm δ κ g hr hz.fst hz.snd)

theorem switched_cost (V X : Type*) [Fintype V] [Fintype X] (P : Profile)
    (kind : Fin n ⊕ J → OrderedPhotonKind) {δ : Fin 3 → ℝ} {d κ m : ℝ}
    (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (hκ : 0<κ) (hm : 0<m) (g : ℝ) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Depth) {N : V → ℕ} {k : ℕ} (D : Routed kind X m M N k),
      let G := D.switched P δ κ g r
      Integrable G (switchedMeasure J V k) ∧
        (∫ z, ‖G z‖ ∂switchedMeasure J V k) ≤ B*(1+(r:ℝ)⁻¹)^(2*Fintype.card V+2*Fintype.card J) *
          ∏ v, (|g|/m)^(N v) := by
  obtain ⟨B,hB,hcost⟩ := routed_cost V X kind hd hδ hκ hm g M
  refine ⟨P.cost*B,mul_nonneg P.cost_nonneg hB,?_⟩
  intro r N k D G
  let K := B*(1+(r:ℝ)⁻¹)^(2*Fintype.card V+2*Fintype.card J) * ∏ v, (|g|/m)^(N v)
  have hG : Measurable G := D.switched_meas P δ κ g hm (measurable_const (a:=r)) measurable_id
  have h (s : Switches k) :
      Integrable (fun z => G (s,z)) (graphMeasure J V) ∧
      (∫ z, ‖G (s,z)‖ ∂graphMeasure J V) ≤ P.packet s * (P.cost*K) := by
    let F := D.graph δ κ g r s
    have hF := hcost r D s
    have hb (z) : ‖G (s,z)‖ ≤ P.cost * P.packet s * ‖F z‖ := by
      change ‖((_ : ℝ):ℂ)*F z‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg (P.freq_bounds _).1 (P.packet_nonneg _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (P.freq_bounds _).2
        (P.packet_nonneg _)) (norm_nonneg _)
    have hdom := hF.1.norm.const_mul (P.cost*P.packet s)
    have hi := hdom.mono' (hG.comp ((measurable_const (a:=s)).prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ hb)
    refine ⟨hi,(integral_mono hi.norm hdom hb).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hF.2 (mul_nonneg P.cost_nonneg (P.packet_nonneg s))).trans_eq
      (by dsimp [K]; ring)
  obtain ⟨hi,ht⟩ := integrate_slices hG.aestronglyMeasurable ((P.packet_mass k).1.mul_const (P.cost*K)) h
  refine ⟨hi,ht.trans_eq ?_⟩
  rw [integral_mul_const,(P.packet_mass k).2]
  dsimp [K]; ring

end UV.SectorPlane.Instantaneous

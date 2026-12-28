import UV.OpticalEndpointFourier
import UV.OpticalEndpointWord

/-! A charged component leaves all remaining momenta, fractions and times independent. Neither an open line nor a closed one assumes that the charged spatial shifts are bounded. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {n : ℕ}
  {R K H : ℝ≥0∞} {l r j k : List (Fin n)}

def Chart (μ : Measure X) (R : ℝ≥0∞) (l r : List (Fin n)) (K : ℝ≥0∞) (ν : Measure Y)
    (F : Modes X n→Y→ℂ) :=
  Measurable (Function.uncurry F) ∧ Bound μ R l r K (fun z=>∫⁻ y,‖F z y‖ₑ ∂ν)

variable {F : Modes X n→Y→ℂ} {G : Modes X n→Z→ℂ}

theorem Chart.join (f : Chart μ R l r K ν F) (g : Chart μ R j k H ρ G) :
    Chart μ R (l++j) (r++k) (K*H) (ν.prod ρ) (fun z p=>F z p.1*G z p.2) := by
  have m : Measurable (fun a : Modes X n×Y×Z=>F a.1 a.2.1*G a.1 a.2.2) :=
    (f.1.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (g.1.comp (measurable_fst.prodMk measurable_snd.snd))
  refine ⟨m,(f.2.mul g.2).mono m.enorm.lintegral_prod_right' (fun z=>?_) le_rfl⟩
  simp_rw [enorm_mul]
  exact le_of_eq (lintegral_prod_mul
    (f.1.comp (measurable_prodMk_left (x:=z))).enorm.aemeasurable
    (g.1.comp (measurable_prodMk_left (x:=z))).enorm.aemeasurable)

omit [SFinite ν] in
theorem Chart.close [SigmaFinite μ] (f : Chart μ R l r K ν F)
    (p : exactList l) (q : exactList r) :
    (∫⁻ z,‖Function.uncurry F z‖ₑ ∂(tuples μ n).prod ν) ≤ 2*(K*R^n) :=
  (lintegral_prod_le _).trans (f.2.finish p q)

theorem open_word {W : Y→Modes X n→ℝ≥0∞} (f : Word μ R l r K ν W)
    {A : Modes X n→Y×Z→ℂ} (m : Measurable (Function.uncurry A))
    (b : ∀ z, ∀ᵐ y ∂ν,(∫⁻ k,‖A z (y,k)‖ₑ ∂ρ)≤W y z) :
    Chart μ R l r K (ν.prod ρ) A :=
  ⟨m,f.2.mono m.enorm.lintegral_prod_right'
    (fun z=>(lintegral_prod_le _).trans (lintegral_mono_ae (b z))) le_rfl⟩

variable {T : ℝ} (D : Modes X n → Y → Z → ℂ)
  (f g : Modes X n → Y → Z → ℝ → ℂ)

def diagonal (T : ℝ) (z : Modes X n) (p : Y×Z×ℝ) :=
  D z p.1 p.2.1 * port T (f z p.1 p.2.1) (g z p.1 p.2.1) p.2.2

theorem trace_word (ht : 0<T) {W : Y→Modes X n→ℝ≥0∞} (u : Word μ R l r K ν W)
    {A B : Side X ℝ n} {w : ℝ→ℝ≥0∞} (mw : Measurable w) (cap : (∫⁻ t,w t ∂times T)≤H)
    (a : A.small μ (times T) R) (b : B.small μ (times T) R)
    (m : Measurable (Function.uncurry (diagonal D f g T)))
    (price : ∀ z, ∀ᵐ y ∂ν,Measurable (D z y) ∧ (∫⁻ k,‖D z y k‖ₑ ∂ρ)≤W y z ∧
      ∀ᵐ k ∂ρ, proper (f z y k) ∧ proper (g z y k) ∧
        (∀ᵐ t ∂times T,‖f z y k t‖ₑ^2≤w t*A.pay t z) ∧
        (∀ᵐ t ∂times T,‖g z y k t‖ₑ^2≤w t*B.pay t z)) :
    Chart μ R (l++A.labels) (r++B.labels) (K*H) (ν.prod (ρ.prod volume)) (diagonal D f g T) := by
  refine ⟨m,(u.2.mul (separated_bound A B mw cap a b)).mono m.enorm.lintegral_prod_right'
    (fun z=>?_) le_rfl⟩
  let Q := separated A B (times T) w z
  refine (lintegral_prod_le _).trans ?_
  change _ ≤ (∫⁻ y,W y z ∂ν)*Q
  have my : Measurable (fun y=>W y z) := u.1.comp (measurable_prodMk_right (y:=z))
  rw [←lintegral_mul_const _ my]
  apply lintegral_mono_ae
  filter_upwards [price z] with y c
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ (mul_le_mul' c.2.1 (le_refl Q))
  rw [←lintegral_mul_const _ c.1.enorm]
  apply lintegral_mono_ae
  filter_upwards [c.2.2] with j d
  simp only [diagonal,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  exact mul_le_mul' le_rfl (port_pay ht d.1 d.2.1 d.2.2.1 d.2.2.2)

end Product

end UV.OpticalMoment

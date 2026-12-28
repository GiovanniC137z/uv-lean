import UV.OpticalEndpointVisit

/-! Any finite number of unsplit visits on one path. Each time or chord parameter is integrated once, even for a vertex with many photons. -/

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

def Word (μ : Measure X) (R : ℝ≥0∞) (l r : List (Fin n)) (K : ℝ≥0∞) (ν : Measure Y)
    (F : Y→Modes X n→ℝ≥0∞) :=
  Measurable (Function.uncurry F) ∧ Bound μ R l r K (fun z=>∫⁻ y,F y z ∂ν)

variable {F : Y→Modes X n→ℝ≥0∞} {G : Z→Modes X n→ℝ≥0∞}

theorem Word.join (f : Word μ R l r K ν F) (g : Word μ R j k H ρ G) :
    Word μ R (l++j) (r++k) (K*H) (ν.prod ρ)
      (fun a z=>F a.1 z*G a.2 z) := by
  have m : Measurable (fun a : (Y×Z)×Modes X n=>F a.1.1 a.2*G a.1.2 a.2) :=
    (f.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.1.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨m,(f.2.mul g.2).mono m.lintegral_prod_left' (fun z=>?_) le_rfl⟩
  exact le_of_eq (lintegral_prod_mul (f.1.comp (measurable_prodMk_right (y:=z))).aemeasurable
    (g.1.comp (measurable_prodMk_right (y:=z))).aemeasurable)

theorem paid_visit (A B : Side X Y n) {w : Y→ℝ≥0∞} (m : Measurable w)
    (cap : (∫⁻ y,w y ∂ν)≤K) (a : A.small μ ν R) (b : B.small μ ν R) :
    Word μ R A.labels B.labels (2*K) ν (together A B w) := by
  have u : Measurable (Function.uncurry (together A B w)) :=
    (m.comp measurable_fst).mul (root_m.comp (A.joint.mul B.joint))
  have h := (simple_bound μ R 2 n).mul (separated_bound A B m cap a b)
  exact ⟨u,h.mono u.lintegral_prod_left' (shared_visit A B m) le_rfl⟩

theorem empty_word (μ : Measure X) (R : ℝ≥0∞) (n : ℕ) :
    Word μ R ([]:List (Fin n)) [] 1 (Measure.dirac ()) (fun _ _=>1) := by
  refine ⟨measurable_const,(simple_bound μ R 1 n).mono measurable_const ?_ le_rfl⟩
  simp

theorem Word.fixed (f : Word μ R l r K ν F) (C : ℝ≥0∞) :
    Word μ R l r (C*K) ν (fun y z=>C*F y z) := by
  have m : Measurable (fun a : Y × Modes X n => C*F a.1 a.2) := measurable_const.mul f.1
  refine ⟨m,((simple_bound μ R C n).mul f.2).mono m.lintegral_prod_left' (fun z=>?_) le_rfl⟩
  exact le_of_eq (lintegral_const_mul C (f.1.comp (measurable_prodMk_right (y:=z))))

end Product

end UV.OpticalMoment

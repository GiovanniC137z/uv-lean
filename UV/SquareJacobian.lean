import UV.SquareDisintegrate
import UV.ExpandedNormalWordIntegralRadialMeasure
import UV.SquareSoftCoefficient

/-! The independent sum and its physical four-dimensional density. The zero value multiplies the normalized closed bridge exactly once. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



open ProbabilityTheory
open scoped NNReal

def totalHop (z : Quad) := z.1.1.1 + z.1.1.2 + z.1.2 + z.2
def density (r : ℝ) (x : V) := ((2*π*r^2)^2)⁻¹ * exp (-(radius x)/(2*r^2))

theorem total_law (σ : ℝ) : (four σ).map totalHop=gauss (2*σ) := by
  have h := physical σ
  rw [←h.map_eq,Measure.map_map (by unfold totalHop;fun_prop) h.measurable]
  have he : (totalHop ∘ hops σ)=(fun x : V => (2*σ) • x) ∘ Prod.snd :=
    funext (hops_sum σ)
  rw [he,←Measure.map_map (by fun_prop) measurable_snd]
  have ha : MeasurePreserving Prod.snd iid standard := measurePreserving_snd
  rw [ha.map_eq]
  rfl

theorem one_gaussian : sourceGaussian 1=gaussianReal 0 1 := by
  rw [sourceGaussian,UV.ContinueCurvatureGaussian.sourceGaussianBase_eq_gaussianReal,
    gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    norm_num [sq_sqrt]

theorem density_eq {r : ℝ} (hr : 0<r) : gauss r =
    volume.withDensity (fun x => ENNReal.ofReal (density r x)) := by
  let v : ℝ≥0 := ⟨r^2,sq_nonneg _⟩
  have hv : v≠0 := ne_of_gt (show 0<v from (show (0:ℝ)<r^2 by positivity))
  have h : (gaussianReal 0 1).map (fun x => r*x)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  letI : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x => r*x)) := by rw [h]; infer_instance
  have he : gauss r = Measure.pi (fun _ : Fin 4 => gaussianReal 0 v) := by
    unfold gauss standard coordinateLaw
    simp only [one_gaussian]
    have hm := Measure.pi_map_pi (μ:=fun _ : Fin 4 => gaussianReal 0 1)
      (f:=fun _ => fun x => r*x) (by fun_prop)
    simp_rw [h] at hm
    exact hm
  have hd : gaussianReal 0 v=volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 v x)) :=
    gaussianReal_of_var_ne_zero 0 hv
  rw [he,hd,UV.ExpandedNormalWord.pi_withDensity_real _ (fun _ => gaussianPDFReal 0 v)
    (fun _ => measurable_gaussianPDFReal _ _),←volume_pi]
  congr 1
  funext x
  rw [←ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  simp only [gaussianPDFReal,v,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←exp_sum,density,radius,dot]
  have hs (t : ℝ) (ht : 0≤t) : √t^4=t^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt ht]
  rw [←Finset.sum_div,Finset.sum_neg_distrib,inv_pow,hs _ (by positivity)]
  simp [sq]

theorem closure_density {a σ : ℝ} (h : σ^2=2*a^2) :
    density (2*σ) 0=UV.SquareMaxwell.g4 a := by
  simp [density,radius,dot,UV.SquareMaxwell.g4,mul_pow,h]
  ring_nf

end UV.ClosedSquare

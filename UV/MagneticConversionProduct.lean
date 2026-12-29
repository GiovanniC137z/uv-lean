import UV.MagneticConversionSize

/-! Cauchy–Schwarz in the relative momentum and Tonelli in total momentum. No compactness or finite rank is used in the estimates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {α β V:Type} [MeasurableSpace α] [MeasurableSpace β] {ν:Measure α} {σ:Measure β} [NormedAddCommGroup V]
variable {W:Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
theorem local_est {f:α→V} (u:MemLp f 2 ν) {a:α→ℝ} (v:MemLp a 2 ν)
    {g:α→W} (m:AEStronglyMeasurable g ν) {C:ℝ} (hc:0≤C)
    (h:∀ᵐ x ∂ν,‖g x‖≤C*‖a x‖*‖f x‖):
    Integrable g ν ∧ (∫ x,‖g x‖ ∂ν)≤C*size ν a*size ν f:=by
  have l:Integrable (fun x=>C*(‖a x‖*‖f x‖)) ν:=(v.norm.integrable_mul u.norm).const_mul C
  have p:∀ᵐ x ∂ν,‖g x‖≤C*(‖a x‖*‖f x‖):=by simp_rw [←mul_assoc];exact h
  have z:=l.mono' m p
  refine ⟨z,(integral_mono_ae z.norm l p).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (size_cs v u) hc

variable [SFinite ν] [SFinite σ]

theorem product_size {a:α→ℝ} {b:β→ℝ} (p:MemLp a 2 ν) (q:MemLp b 2 σ):
    MemLp (fun x:α×β=>a x.1*b x.2) 2 (ν.prod σ) ∧
    size (ν.prod σ) (fun x=>a x.1*b x.2)=size ν a*size σ b:=by
  refine ⟨(memLp_two_iff_integrable_sq_norm (p.1.comp_fst.mul q.1.comp_snd)).mpr ?_,?_⟩
  · change Integrable (fun x:α×β=>‖a x.1*b x.2‖^2) (ν.prod σ)
    simp only [norm_mul,mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm p.1).mp p).mul_prod
      ((memLp_two_iff_integrable_sq_norm q.1).mp q)
  apply (sq_eq_sq₀ (size_nn ..) (mul_nonneg (size_nn ..) (size_nn ..))).mp
  rw [size_sq,mul_pow,size_sq,size_sq]
  simp only [norm_mul,mul_pow]
  exact integral_prod_mul (fun x=>‖a x‖^2) (fun y=>‖b y‖^2)

theorem relative_size {f:α×β→V} (u:MemLp f 2 (ν.prod σ)) {b:β→ℝ} (p:MemLp b 2 σ)
    {g:α×β→W} (m:Integrable g (ν.prod σ)) {C:ℝ} (hc:0≤C)
    (h:∀ x y,‖g (x,y)‖≤C*‖b y‖*‖f (x,y)‖):
    MemLp (fun x=>∫ y,g (x,y) ∂σ) 2 ν ∧
    size ν (fun x=>∫ y,g (x,y) ∂σ)≤C*size σ b*size (ν.prod σ) f:=by
  have l:= (memLp_two_iff_integrable_sq_norm u.1).mp u
  have a:=m.integral_prod_left.1
  have t:∀ᵐ x ∂ν,‖∫ y,g (x,y) ∂σ‖^2≤(C*size σ b)^2*(∫ y,‖f (x,y)‖^2 ∂σ):=by
    filter_upwards [l.prod_right_ae,u.1.prodMk_left,m.1.prodMk_left] with x s z k
    have q:=((norm_integral_le_integral_norm _).trans
      (local_est ((memLp_two_iff_integrable_sq_norm z).mpr s) p k hc (.of_forall (h x))).2)
    rw [←size_sq σ (fun y=>f (x,y)),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) q 2
  have j:=l.integral_prod_left.const_mul ((C*size σ b)^2)
  have i:=j.mono' (a.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (show ∀ᵐ x ∂ν, ‖‖∫ y,g (x,y) ∂σ‖^2‖≤_ from by simp only [Real.norm_of_nonneg (sq_nonneg _)];exact t)
  refine ⟨(memLp_two_iff_integrable_sq_norm a).mpr i,?_⟩
  apply (sq_le_sq₀ (size_nn ..) (mul_nonneg (mul_nonneg hc (size_nn ..)) (size_nn ..))).mp
  rw [size_sq,mul_pow,size_sq,integral_prod _ l,←integral_const_mul]
  exact integral_mono_ae i j t


end UV.Conversion

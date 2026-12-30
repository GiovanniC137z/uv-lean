import UV.MarginalLeg

/-! Exactly one shared score is evaluated after summing all routed
coordinates. ENNReal Tonelli keeps every intermediate formula valid
before the convergence estimate has been applied. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace UV.Marginal

def density (last : ℝ) : List ℝ → ℝ → ℝ
  | [] => leg last
  | c :: cs => mix (leg c) (density last cs)

def route (last : ℝ) : List ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞
  | [], g => ∫⁻ k : Plane, ENNReal.ofReal (pair k) * g (last*k.1)
  | c :: cs, g => ∫⁻ k : Plane, ENNReal.ofReal (pair k) *
      route last cs (fun z => g (c*k.1+z))

theorem density_fits {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0) :
    Fits (density last cs) cs.length := by
  induction cs with
  | nil => exact leg_fits hl
  | cons c cs ih => exact (convolution (leg_fits (hs c List.mem_cons_self))
      (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)))).1

theorem mix_lintegral {f d : ℝ → ℝ} {n : ℕ} (hf : Fits f 0) (hd : Fits d n)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : ℝ, ENNReal.ofReal (f x) * ∫⁻ z, ENNReal.ofReal (d z) * g (x+z)) =
    ∫⁻ s, ENNReal.ofReal (mix f d s) * g s := by
  have H := convolution hf hd
  have e (x : ℝ) :
      ENNReal.ofReal (f x) * (∫⁻ z, ENNReal.ofReal (d z) * g (x+z)) =
      ∫⁻ s, ENNReal.ofReal (f x*d (s-x)) * g s := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_add_left_eq_self
      (μ:=volume) (fun s => ENNReal.ofReal (f x*d (s-x))*g s) x]
    exact lintegral_congr fun z => by
      rw [add_sub_cancel_left,ENNReal.ofReal_mul (hf.pos x).le,mul_assoc]
  simp_rw [e]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun s => ?_
    rw [mix,ofReal_integral_eq_lintegral_ofReal (H.2 s)
      (.of_forall fun x => (mul_pos (hf.pos x) (hd.pos (s-x))).le)]
    exact lintegral_mul_const _ (by have a := hf.1;have b := hd.1;fun_prop)
  have a := hf.1
  have b := hd.1
  apply Measurable.aemeasurable
  unfold Function.uncurry
  fun_prop

theorem push_score {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    route last cs g = ∫⁻ s, ENNReal.ofReal (density last cs s) * g s := by
  induction cs generalizing g with
  | nil => exact leg_density hl hg
  | cons c cs ih =>
    have ht : ∀ b ∈ cs, b ≠ 0 := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have hc := hs c List.mem_cons_self
    have hd := density_fits hl ht
    let q := fun x => ∫⁻ z : ℝ, ENNReal.ofReal (density last cs z) * g (x+z)
    have hq : Measurable q := by
      have hm := hd.1
      exact Measurable.lintegral_prod_right'
        (f:=fun p : ℝ × ℝ => ENNReal.ofReal (density last cs p.2) * g (p.1+p.2)) (by fun_prop)
    rw [route,density,←mix_lintegral (leg_fits hc) hd hg,←leg_density hc hq]
    refine lintegral_congr fun k => ?_
    rw [ih ht (show Measurable (fun z => g (c*k.1+z)) by fun_prop)]

end UV.Marginal

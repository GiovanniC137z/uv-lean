import UV.LocalFinishLaws
/-! Derivatives of the logarithm on one normalized sector and of the
mixture. The regularity assumption concerns only the finite tested
directions. No independence of the conditional Hessians is used. -/
noncomputable section
namespace UV.LocalLaws
open Real MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (u : E) (f : E → ℝ) := fun y => fderiv ℝ f y u
def part (f : E → ℝ) := fun y => exp (-(f y))
def hess (f : E → ℝ) (a b : E) := D b (D a f) 0
def four (f : E → ℝ) (a b c d : E) := D d (D c (D b (D a f))) 0

structure Tested (f : E → ℝ) : Prop where
  zero : f 0=0
  current : ∀ a,D a f 0=0
  d0 : Differentiable ℝ f
  d1 : ∀ a,Differentiable ℝ (D a f)
  d2 : ∀ a b,Differentiable ℝ (D b (D a f))
  d3 : ∀ a b c,Differentiable ℝ (D c (D b (D a f)))

variable {f g : E → ℝ}

private theorem Dneg (a : E) (hf : Differentiable ℝ f) : D a (-f)= -D a f := by
  funext x
  simp only [D,((hf x).hasFDerivAt.neg).fderiv,ContinuousLinearMap.neg_apply,Pi.neg_apply]

private theorem Dmul (a : E) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D a (f*g)=f*D a g+g*D a f := by
  funext x
  simp only [D,((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,Pi.mul_apply,
    smul_eq_mul]

private theorem Dadd (a : E) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D a (f+g)=D a f+D a g := by
  funext x
  simp only [D,((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,Pi.add_apply]

theorem Tested.first (h : Tested f) (a : E) : D a (part f)= -(part f*D a f) := by
  funext x
  unfold D part
  change (fderiv ℝ (fun y => exp ((-f) y)) x) a = _
  rw [((h.d0 x).hasFDerivAt.neg.exp).fderiv]
  simp

theorem Tested.hess (h : Tested f) (a b : E) :
    LocalLaws.hess (part f) a b = -LocalLaws.hess f a b := by
  have hp : Differentiable ℝ (part f) := h.d0.neg.exp
  rw [LocalLaws.hess,h.first,Dneg _ (hp.mul (h.d1 a)),Dmul _ hp (h.d1 a)]
  simp [h.current,h.first,LocalLaws.hess,part,h.zero]

private theorem D3mul (b c d : E)
    (f0 : Differentiable ℝ f) (g0 : Differentiable ℝ g)
    (f1 : ∀ u,Differentiable ℝ (D u f)) (g1 : ∀ u,Differentiable ℝ (D u g))
    (f2 : ∀ u v,Differentiable ℝ (D v (D u f)))
    (g2 : ∀ u v,Differentiable ℝ (D v (D u g)))
    (fZ : f 0=1) (gZ : g 0=0) (fD : ∀ u,D u f 0=0) :
    D d (D c (D b (f*g))) 0 =
      D d (D c (D b g)) 0 + D b g 0*LocalLaws.hess f c d + D c g 0*LocalLaws.hess f b d +
        D d g 0*LocalLaws.hess f b c := by
  rw [Dmul b f0 g0,Dadd c (f0.mul (g1 b)) (g0.mul (f1 b)),
    Dmul c f0 (g1 b),Dmul c g0 (f1 b)]
  have hp := f0.mul (g2 b c)
  have hq := (g1 b).mul (f1 c)
  have hr := g0.mul (f2 b c)
  have hs := (f1 b).mul (g1 c)
  rw [Dadd d (hp.add hq) (hr.add hs),Dadd d hp hq,Dadd d hr hs,
    Dmul d f0 (g2 b c),Dmul d (g1 b) (f1 c),Dmul d g0 (f2 b c),Dmul d (f1 b) (g1 c)]
  simp only [Pi.add_apply,Pi.mul_apply,fZ,gZ,fD,LocalLaws.hess]
  ring

theorem Tested.four (h : Tested f) (a b c d : E) :
    LocalLaws.four (part f) a b c d =
      -LocalLaws.four f a b c d+LocalLaws.hess f a b*LocalLaws.hess f c d+
        LocalLaws.hess f a c*LocalLaws.hess f b d+LocalLaws.hess f a d*LocalLaws.hess f b c := by
  have p : Differentiable ℝ (part f) := h.d0.neg.exp
  have p1 (u : E) : Differentiable ℝ (D u (part f)) := by
    rw [h.first]; exact (p.mul (h.d1 _)).neg
  have p2 (u v : E) : Differentiable ℝ (D v (D u (part f))) := by
    rw [h.first,Dneg _ (p.mul (h.d1 u)),Dmul _ p (h.d1 u)]
    exact ((p.mul (h.d2 _ _)).add ((h.d1 _).mul (p1 _))).neg
  have z (u : E) : D u (part f) 0=0 := by simp [h.first,h.current]
  have m0 := p.mul (h.d1 a)
  have m1 := (p.mul (h.d2 a b)).add ((h.d1 a).mul (p1 b))
  have m2 := ((p.mul (h.d3 a b c)).add ((h.d2 a b).mul (p1 c))).add
    (((h.d1 a).mul (p2 b c)).add ((p1 b).mul (h.d2 a c)))
  have mk1 : Differentiable ℝ (D b (part f*D a f)) := by
    rw [Dmul b p (h.d1 a)];exact m1
  have mk2 : Differentiable ℝ (D c (D b (part f*D a f))) := by
    rw [Dmul b p (h.d1 a),Dadd c (p.mul (h.d2 a b)) ((h.d1 a).mul (p1 b)),
      Dmul c p (h.d2 a b),Dmul c (h.d1 a) (p1 b)];exact m2
  rw [LocalLaws.four,h.first,Dneg b m0,Dneg c mk1,Dneg d mk2,Pi.neg_apply,
    D3mul b c d p (h.d1 a) p1 (h.d2 a) p2 (h.d3 a) (by simp [part,h.zero]) (h.current a) z,
    h.hess,h.hess,h.hess]
  unfold LocalLaws.four LocalLaws.hess
  ring

def cov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Ω → ℝ) :=
  (∫ i,A i*B i ∂μ) - (∫ i,A i ∂μ)*(∫ i,B i ∂μ)

/-- The tested sector partition functions may be differentiated under
the common expectation at orders two and four. These are hypotheses on
the unlogged source. The conclusion concerns its negative logarithm. -/
theorem annealed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → E → ℝ) (F : E → ℝ)
    (cond : ∀ i,Tested (W i)) (full : Tested F)
    (avg : part F = fun y => ∫ i,part (W i) y ∂μ)
    (test2 : ∀ a b, hess (fun y => ∫ i,part (W i) y ∂μ) a b =
      ∫ i,hess (part (W i)) a b ∂μ)
    (test4 : ∀ a b c d, four (fun y => ∫ i,part (W i) y ∂μ) a b c d =
      ∫ i,four (part (W i)) a b c d ∂μ)
    (hi : ∀ a b c d, Integrable (fun i => four (W i) a b c d) μ)
    (hp : ∀ a b c d, Integrable (fun i => hess (W i) a b*hess (W i) c d) μ) :
    (∀ a b, hess F a b=∫ i,hess (W i) a b ∂μ) ∧
    ∀ a b c d, four F a b c d=(∫ i,four (W i) a b c d ∂μ) -
      (cov μ (fun i => hess (W i) a b) (fun i => hess (W i) c d) +
       cov μ (fun i => hess (W i) a c) (fun i => hess (W i) b d) +
       cov μ (fun i => hess (W i) a d) (fun i => hess (W i) b c)) := by
  have two (a b) : hess F a b=∫ i,hess (W i) a b ∂μ := by
    have t := test2 a b
    rw [←avg,full.hess] at t
    simp_rw [(cond _).hess,integral_neg] at t
    exact neg_injective t
  refine ⟨two,?_⟩
  intro a b c d
  have t := test4 a b c d
  rw [←avg,full.four] at t
  simp_rw [(cond _).four,two] at t
  let Q := fun i => -four (W i) a b c d
  let M := fun k l r s i => hess (W i) k l*hess (W i) r s
  have h1 : Integrable Q μ := (hi a b c d).neg
  have h2 : Integrable (fun i => Q i+M a b c d i) μ := h1.add (hp a b c d)
  have h3 : Integrable (fun i => Q i+M a b c d i+M a c b d i) μ := h2.add (hp a c b d)
  rw [integral_add h3 (hp a d b c),integral_add h2 (hp a c b d),integral_add h1 (hp a b c d)] at t
  unfold Q at t
  rw [integral_neg] at t
  unfold cov
  linarith

end UV.LocalLaws

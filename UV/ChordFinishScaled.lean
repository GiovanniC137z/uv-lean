import UV.ChordFinishLaw
/-! A common slower displacement direction controls all field and lapse
derivatives with one polynomial loss at finite charge. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Jet.slow {n : ℕ} {f : I → V → ℂ} (h : Jet u f n)
    {a : I → ℝ} (ca : Continuous a) (ha : ∀ i, ‖a i‖ ≤ 1) :
    Jet (fun i => a i • u i) f n := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hf,g,d,hg⟩ := h
    have j := independent (fun i => a i • u i) n ca zero_le_one ha
    refine ⟨hf,_,?_,(j.map Complex.ofRealCLM).mul (ih hg)⟩
    intro i z s
    have D := (d i z (s*a i)).scomp s ((hasDerivAt_id' s).mul_const (a i))
    simpa only [Function.comp_def,smul_smul,one_mul,Complex.real_smul,Complex.ofRealCLM_apply] using D

theorem Jet.slow_exp {n : ℕ} {f : I → V → ℂ} (h : Jet u f n)
    {a : I → ℝ} (ca : Continuous a) (ha : ∀ i, ‖a i‖ ≤ 1) (pos : ∀ i, 0<a i)
    (hr : ∀ i z, (f i z).re ≤ 0) :
    Jet (fun i => a i • u i) (fun i z => Complex.exp (f i z / (a i:ℂ))) n := by
  have base : Poly (fun i z => Complex.exp (f i z / (a i:ℂ))) := by
    refine ⟨(h.poly.1.div (Complex.continuous_ofReal.comp (ca.comp continuous_fst))
      (fun p => Complex.ofReal_ne_zero.mpr (pos p.1).ne')).cexp,1,zero_le_one,0,fun i z => ?_⟩
    simpa only [Complex.norm_exp,Complex.div_ofReal_re,pow_zero,mul_one,Real.exp_le_one_iff] using
      div_nonpos_of_nonpos_of_nonneg (hr i z) (pos i).le
  induction n with
  | zero => exact base
  | succ n ih =>
    have hl := ih h.lower
    obtain ⟨_,g,d,hg⟩ := h
    refine ⟨base,_,?_,hl.mul (hg.slow ca ha)⟩
    intro i z s
    have D := (((d i z (s*a i)).scomp s ((hasDerivAt_id' s).mul_const (a i))).div_const (a i:ℂ)).cexp
    simpa only [Function.comp_def,smul_smul,one_mul,Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (pos i).ne')] using D

theorem Jet.pow {n : ℕ} {f : I → V → ℂ} (h : Jet u f n) (p : ℕ) :
    Jet u (fun i z => (f i z)^p) n := by
  induction p with
  | zero => simp only [pow_zero]; exact fixed u n _
  | succ p ih => simp_rw [pow_succ]; exact ih.mul h

variable [DiscreteTopology I]
theorem scaled_field (n : ℕ) {A : I → V → E} (ha : ∀ i, ContDiff ℝ ∞ (A i))
    {R : I → ℝ} (hr : ∀ i, 1≤R i)
    (hb : ∀ i (k : ℕ), k≤n → ∀ z, ‖iteratedFDeriv ℝ k (A i) z‖ ≤ R i)
    (x : I → V) {t : I × ℝ → ℝ} (ct : Continuous t) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    Jet (fun i : I × ℝ => u i.1)
      (fun i z => (R i.1)⁻¹ • A i.1 (x i.1+t i • z)) n := by
  suffices H : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (B : I → V → F),
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i z, ‖B i z‖ ≤ R i) →
      Poly (fun (i : I × ℝ) z => (R i.1)⁻¹ • B i.1 (x i.1+t i • z)) by
    induction n generalizing E with
    | zero => exact H E A ha (fun i z => by simpa using hb i 0 le_rfl z)
    | succ n ih =>
      have dh i : ContDiff ℝ ∞ (fderiv ℝ (A i)) := (ha i).fderiv_right (by simp)
      have der := ih dh (fun i k hk z => by rw [norm_iteratedFDeriv_fderiv]; exact hb i (k+1) (Nat.succ_le_succ hk) z)
      have cu : Continuous u := continuous_of_discreteTopology
      have du := independent (fun i : I × ℝ => u i.1) n (ct.smul (cu.comp continuous_fst)) zero_le_one
        (fun i => by rw [norm_smul]; exact mul_le_one₀ (ht i) (norm_nonneg _) (hu i.1))
      refine ⟨H E A ha (fun i z => by simpa using hb i 0 (Nat.zero_le _) z),_,?_,der.ap du⟩
      intro i z s
      exact (((ha i.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (((velocity z (u i.1) s).const_smul (t i)).const_add (x i.1))).const_smul _
  intro F _ _ B hB hb'
  have c : Continuous (Function.uncurry B) := continuous_prod_of_discrete_left.mpr (fun i => (hB i).continuous)
  have cx : Continuous x := continuous_of_discreteTopology
  have cr : Continuous (fun i => (R i)⁻¹) := continuous_of_discreteTopology
  refine ⟨(cr.comp continuous_fst.fst).smul (c.comp (continuous_fst.fst.prodMk
    ((cx.comp continuous_fst.fst).add ((ct.comp continuous_fst).smul continuous_snd)))),1,zero_le_one,0,?_⟩
  intro i z
  have r := zero_lt_one.trans_le (hr i.1)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr r).le,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (hb' _ _) (by positivity)).trans_eq (inv_mul_cancel₀ r.ne')

def line (A : V → V) (x z : V) := ∫ t in (0:ℝ)..1, ⟪z,A (x+t • z)⟫

theorem scaled_line (n : ℕ) {A : I → V → V} (ha : ∀ i, ContDiff ℝ ∞ (A i))
    {R : I → ℝ} (hr : ∀ i, 1≤R i)
    (hb : ∀ i (k : ℕ), k≤n → ∀ z, ‖iteratedFDeriv ℝ k (A i) z‖ ≤ R i)
    (x : I → V) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Jet u (fun i z => (R i)⁻¹ * line (A i) (x i) z) n := by
  let τ := fun a : I × ℝ => min (max a.2 0) 1
  have ht (a) : ‖τ a‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right ..) zero_le_one)]
    exact min_le_right ..
  have h := scaled_field n ha hr hb x (by unfold τ; fun_prop) ht hu
  have cu : Continuous u := continuous_of_discreteTopology
  have w := (disp n (cu.comp (continuous_fst (Y:=ℝ))) (fun a => hu a.1)).map (innerSL ℝ)
  convert avg_jet hu (w.ap h) using 1
  funext i z
  unfold line avg
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t h'
  rw [uIcc_of_le zero_le_one] at h'
  simp [τ,max_eq_left h'.1,min_eq_left h'.2]
  exact Or.inl rfl

end UV.RelativeSoft.Chord

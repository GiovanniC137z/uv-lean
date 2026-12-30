import UV.CoherentMaximum

/-! A solution with zero initial data vanishes. The argument uses the positive oscillator potential and uniform decay at spatial infinity on finite heat intervals. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



variable {f g : ℝ → Space n → ℂ}

theorem Solution.sub (hf : Solution w f) (hg : Solution w g) :
    Solution w (fun t x => f t x - g t x) := by
  refine ⟨hf.1.sub hg.1, ?_,?_⟩
  · intro T ε he
    obtain ⟨R,hR⟩ := hf.2.1 T (ε/2) (by positivity)
    obtain ⟨S,hS⟩ := hg.2.1 T (ε/2) (by positivity)
    refine ⟨max R S,fun t ht x hx => (norm_sub_le _ _).trans ?_⟩
    rw [max_le_iff] at hx
    linarith [hR t ht x hx.1,hS t ht x hx.2]
  intro t ht x
  obtain ⟨a,A,h₁,h₂,h₃⟩ := hf.2.2 t ht x
  obtain ⟨b,B,k₁,k₂,k₃⟩ := hg.2.2 t ht x
  refine ⟨fun i y => a i y-b i y,fun i => A i-B i,fun i s => (h₁ i s).sub (k₁ i s),
    fun i => (h₂ i).sub (k₂ i),?_⟩
  rw [Finset.sum_sub_distrib,smul_sub,smul_sub,sub_sub_sub_comm]
  exact h₃.sub k₃

theorem Solution.maximum (hf : Solution w f) (h₀ : ∀ x,f 0 x=0) (L : ℂ →L[ℝ] ℝ)
    (hT : 0≤T) (y : Space n) : L (f T y) ≤ 0 := by
  by_contra! h
  let δ := L (f T y)/(2*(1+T))
  have hd : 0<δ := by unfold δ;positivity
  let F := fun t x => L (f t x) - δ*(1+t)
  have hpos : 0<F T y := by
    unfold F δ
    have h1 : 0<1+T := by positivity
    field_simp
    linarith
  obtain ⟨R,hR⟩ := hf.2.1 T (δ/(1+‖L‖)) (by positivity)
  let s := Icc 0 T ×ˢ Metric.closedBall (0:Space n) (max R ‖y‖)
  have c : ContinuousOn (Function.uncurry F) s :=
    (L.continuous.comp_continuousOn (hf.1.mono fun _ hp => ⟨hp.1.1,trivial⟩)).sub
      ((continuous_const.mul (continuous_const.add continuous_fst)).continuousOn)
  have hmem : (T,y) ∈ s := ⟨⟨hT,le_rfl⟩,by simp [Metric.mem_closedBall]⟩
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn
    ⟨_,hmem⟩ c
  have hx : 0<F t x := hpos.trans_le (hm hmem)
  have tall (u : ℝ) (hu : u ∈ Icc 0 T) (z : Space n) : F u z ≤ F t x := by
    by_cases hz : ‖z‖≤max R ‖y‖
    · exact hm (show (u,z) ∈ s from ⟨hu,by simpa [Metric.mem_closedBall] using hz⟩)
    have hz' : R≤‖z‖ := (le_max_left _ _).trans (le_of_not_ge hz)
    have hn := (le_abs_self (L (f u z))).trans (L.le_opNorm (f u z))
    have he := (le_div_iff₀ (by positivity : 0<1+‖L‖)).mp (hR u hu z hz')
    apply le_trans _ hx.le
    unfold F
    nlinarith [norm_nonneg (f u z),mul_nonneg hd.le hu.1]
  have htp : 0<t := lt_of_le_of_ne ht.1 fun he => by
    subst t
    simp [F,h₀] at hx
    linarith
  obtain ⟨a,A,h₁,h₂,h₃⟩ := hf.2.2 t htp x
  have hs : ∑ i,L (A i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply spatial_test (fun s => proj_deriv (h₁ i s) L) (proj_deriv (h₂ i) L)
    intro s
    simpa [F] using tall t ht (x+s • axis i)
  have dt := time_test htp ((proj_deriv h₃ L).sub (((hasDerivAt_id' t).const_add 1).const_mul δ))
    (fun u hu => tall u ⟨hu.1,hu.2.trans ht.2⟩ x)
  simp only [map_sub,map_smul,map_sum,smul_eq_mul,mul_one] at dt
  have hn : 0≤L (f t x) := by unfold F at hx; nlinarith
  nlinarith [mul_nonneg (by positivity : 0≤w^2*‖x‖^2/2) hn]

theorem Solution.unique (hf : Solution w f) (hg : Solution w g)
    (h₀ : f 0=g 0) (hT : 0≤T) : f T=g T := by
  have hh (L : ℂ →L[ℝ] ℝ) (x : Space n) : L (f T x)=L (g T x) := by
    have h₁ := (hf.sub hg).maximum (by simp [h₀]) L hT x
    have h₂ := (hg.sub hf).maximum (by simp [h₀]) L hT x
    exact le_antisymm (sub_nonpos.mp (by rwa [map_sub] at h₁))
      (sub_nonpos.mp (by rwa [map_sub] at h₂))
  exact funext fun x => Complex.ext (hh Complex.reCLM x) (hh Complex.imCLM x)

end UV.CoherentVisit

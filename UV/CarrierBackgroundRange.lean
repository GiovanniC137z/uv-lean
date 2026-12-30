import UV.CarrierBackgroundBounded

/-! Solve the massive shift by density and the closed graph estimate. -/
noncomputable section
open Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.CarrierBackground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Submodule ℂ H} {S : R →ₗ[ℂ] H}

theorem real_zero (hs : skew S) (x : R) : ⟪(x:H),S x⟫.re=0 := by
  have h := congrArg Complex.re (skew_inner hs x x)
  rw [Complex.neg_re] at h
  have e : ⟪S x,(x:H)⟫.re=⟪(x:H),S x⟫.re := inner_re_symm (𝕜:=ℂ) _ _
  linarith

theorem dense [CompleteSpace H] (hs : skew S) {m : ℝ} (hm : 0<m) :
    (LinearMap.range (shift S m)).topologicalClosure=⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro y hy
  have h (x : R) : ⟪S x,y⟫ = -⟪(x:H),(m:ℂ) • y⟫ := by
    have ht : ⟪(m:ℂ) • (x:H)+S x,y⟫=0 := hy _ ⟨x,rfl⟩
    rw [inner_add_left,inner_smul_left] at ht
    rw [inner_smul_right]
    simp only [Complex.conj_ofReal] at ht
    linear_combination ht
  obtain ⟨x,rfl,he⟩ := (hs _ _).mp h
  have ha := real_zero hs x
  rw [he,inner_smul_right,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at ha
  have h0 : ‖(x:H)‖^2=0 := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact (mul_eq_zero.mp ha).resolve_left hm.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

theorem onto [CompleteSpace H] (hs : skew S) {m : ℝ} (hm : 0<m) (f : H) :
    ∃ x,shift S m x=f := by
  have hh : f ∈ (LinearMap.range (shift S m)).topologicalClosure := by rw [dense hs hm]; trivial
  change f ∈ closure (LinearMap.range (shift S m) : Set H) at hh
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hh
  choose x hx using (show ∀ n,∃ a,shift S m a=y n from hy)
  have hc : CauchySeq (fun n => (x n:H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε*m) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    have ha := lower hs hm (x i-x j)
    rw [map_sub,hx,hx] at ha
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ha ((div_lt_iff₀ hm).mpr ?_)
    simpa only [dist_eq_norm] using hN i hi j hj
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => S (x n)) atTop (𝓝 (f-(m:ℂ) • a)) := by
    refine (ht.sub (ha.const_smul (m:ℂ))).congr (fun n => ?_)
    change y n - (m:ℂ) • (x n:H)=_
    rw [←hx]
    exact add_sub_cancel_left _ _
  obtain ⟨w,rfl,hw⟩ := closed hs ha hz
  exact ⟨w,show (m:ℂ) • (w:H)+S w=f by rw [hw,add_sub_cancel]⟩

end UV.CarrierBackground

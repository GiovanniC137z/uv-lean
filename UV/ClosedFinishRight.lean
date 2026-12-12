import UV.ClosedFinishResummed
/-! Witness every successive derivative on the physical half-line.
In particular the iterated derivatives entering the Taylor polynomial
are computed on the boundary by genuine one-sided limits. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

open private weightedMark weighted_laplace_derivative from UV.NeutralTipChargeTaylor
variable {d T κ g:ℝ}

private theorem selected_law_tail (hT:0<T) (hd:0<d) (hk:0<κ) (hg:g≠0) :
    let z := |g| * T
    let ν := oddLaw z (fun n => pathKernel hT hd hk (2*n+1) ∘ₘ hopTimes T (2*n+1))
    Tendsto (fun t:ℝ => t^10*ν.real {x|t<(x:ℝ)}) atTop
      (𝓝 (z*cosh z*chordConstant κ (neutralTipValue^2)/sinh z)) := by
  intro z ν
  let K := fun n=>pathKernel hT hd hk (2*n+1)
  letI := heat_step_probability hk
  letI := neutral_reference_probability hT
  obtain ⟨prob,m,nn,⟨B,hB,bound⟩,tip⟩ := neutral_density_data
  letI := prob
  obtain ⟨C,est⟩ := cubic_fixed_hop_bounds (Ω:=SlabMarks T) (E:=CurrentSpace) hd hk
    m (fun r _=>nn r) hB bound tip (physicalGaussBudget d (neutralReferenceLaw hT) 11)
  have atTimes (n) : ∀ᵐ τ ∂hopTimes T (2*n+1),
      Tendsto (fun t:ℝ=>t^10*(K n τ).real {x|t<(x:ℝ)}) atTop
        (𝓝 (((2*n+1:ℕ):ℝ)*chordConstant κ (neutralTipValue^2))) ∧
      ∀ t:ℝ,1≤t → t^10*(K n τ).real {x|t<(x:ℝ)} ≤ C*((2*n+1:ℕ):ℝ)^21 := by
    filter_upwards [marks_prepared hT hd hk (2*n+1)] with τ hprep
    obtain ⟨q⟩ := hprep
    let p := q.toSlab hT.le hd
    letI := p.probability
    have h := est p.law (2*n+1) (by omega) p.sample p.current p.gauss p.measurable_sample p.stationary (by
      intro i j ij
      obtain ⟨r,k,bd,eq⟩ := p.pairs i j ij
      exact ⟨k, eq ▸ marked_pair_domination _ _ r k bd⟩) p.chord p.gauss_nonneg p.gauss_integrable p.gauss_bound
    have ev (t:ℝ) : (K n τ).real {x|t<(x:ℝ)} =
        p.law.real {ω | t < halfEnergy (fun v => ∑ i, p.current i v) ω + p.gauss ω} := by
      conv_lhs => unfold K;rw [←p.cost_law]
      rw [map_measureReal_apply (μ:=p.law) (s:={x : ℝ≥0 | t < (x:ℝ)}) p.measurable_cost (measurableSet_lt measurable_const measurable_subtype_coe)]
      congr 1
      ext ω
      exact congrArg (t < ·) (p.energy ω) |>.to_iff
    simp_rw [ev]
    exact h
  have avg (n) := averaged_cost_law (hopTimes T (2*n+1)) (K n) (2*n+1)
    (D:=chordConstant κ (neutralTipValue^2)) (C:=C)
    ((atTimes n).mono fun _ x=>x.1) (fun t ht => (atTimes n).mono fun _ x=>x.2 t ht)
  exact odd_law_tail (mul_pos (abs_pos.mpr hg) hT) (fun n=>K n ∘ₘ hopTimes T (2*n+1))
    (fun n=>(avg n).1) (fun n=>(avg n).2)

private theorem transform_derivatives (ν:Measure ℝ≥0) [IsProbabilityMeasure ν]
    (F:ℝ→ℝ) (m:ℝ) (eq:EqOn F (fun u=>m*costTransform u ν) (Ici 0))
    {D:ℝ} (lim:Tendsto (fun t:ℝ=>t^10*ν.real {x|t<(x:ℝ)}) atTop (𝓝 D))
    (k:ℕ) (hk:k<9) (u:ℝ) (hu:0≤u) :
    HasDerivWithinAt (iteratedDerivWithin k F (Ici 0))
      (iteratedDerivWithin (k+1) F (Ici 0) u) (Ici 0) u := by
  let L (j:ℕ) (s:ℝ) := m*∫ x:ℝ≥0,weightedMark x j s ∂ν
  have a := moments_of_tenth_tail ν (measurable_subtype_coe : Measurable (fun x:ℝ≥0=>(x:ℝ)))
    (fun x=>x.2) lim
  have b (j:ℕ) (hj:j<9) (s:ℝ) (hs:0≤s) : HasDerivWithinAt (L j) (L (j+1) s) (Ici 0) s :=
    (weighted_laplace_derivative ν (measurable_subtype_coe : Measurable (fun x:ℝ≥0=>(x:ℝ)))
      (fun x=>x.2) j (a j hj.le) (a (j+1) hj) hs).const_mul m
  have c (j:ℕ) (hj:j≤9) : EqOn (iteratedDerivWithin j F (Ici 0)) (L j) (Ici 0) := by
    induction j with
    | zero => simpa [L,weightedMark,costTransform] using eq
    | succ j ih =>
      intro s hs
      have v := ih (by omega)
      rw [iteratedDerivWithin_succ,derivWithin_congr v (v hs)]
      exact (b j hj s hs).derivWithin (uniqueDiffOn_Ici _ s hs)
  rw [c (k+1) hk hu]
  exact (b k hk u hu).congr (c k hk.le) (c k hk.le hu)

/-- Explicit witnesses for all nine derivatives from the right, also
at zero charge squared, for the entire summed amplitude. -/
theorem comparison_right_derivatives (μ:Vacuum) (vac:IsSlabVacuum μ)
    (hT:0<T) (hd:0<d) (hk:0<κ) (hg:g≠0) (M Ms:ℝ)
    (k:ℕ) (k9:k<9) (u:ℝ) (hu:0≤u) :
    let F := neutralComparison μ hT hd hk g M Ms
    HasDerivWithinAt (iteratedDerivWithin k F (Ici 0))
      (iteratedDerivWithin (k+1) F (Ici 0) u) (Ici 0) u := by
  intro F
  let z := |g| * T
  have hz := mul_pos (abs_pos.mpr hg) hT
  let laws := fun n=>pathKernel hT hd hk (2*n+1) ∘ₘ hopTimes T (2*n+1)
  let ν := oddLaw z laws
  letI : IsProbabilityMeasure ν := odd_law_probability hz laws
  let m := exp (-(T*(M+Ms))) * sinh z
  have eq : EqOn F (fun t=>m*costTransform t ν) (Ici 0) := by
    intro t ht
    rw [show F t=_ from comparison_full_transfer μ vac hT hd hk g M Ms ht]
    dsimp only
    rw [show m*costTransform t ν=exp (-(T*(M+Ms)))*∑' n,hopWeight z n*costTransform t (laws n)
      from odd_slab_laplace_sum hz _ laws ht]
    unfold slabAmplitude
    congr 1
    exact tsum_congr fun n=>ordered_hop_term _ hT ht _
  exact transform_derivatives ν F m eq (selected_law_tail hT hd hk hg) k k9 u hu

end UV.SeamResummed

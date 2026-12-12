import UV.ThermalFinishReversal

/-! The ordinary switched determinant and the common-depth bounds with a
temporal primitive. No differentiability or continuity is used on sampled
backgrounds. The same position-space cycles give the nuclear determinant
and define the measurable average. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Topology
namespace UV.SectorPlane.Instantaneous
section


variable (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable A)
    {P : TwoBandPoint → ℝ} (hP : Measurable P) {m g : ℝ} (hg : |g| < m) (q : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)

def switchedSlabLog : ℂ := -(∑' n : ℕ,
  switchedSlabCycle T hA hP ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb n / (n+1))

theorem switched_slab_determinant {I : Type*} [DecidableEq I]
    (b : HilbertBasis I ℂ (Lp ℂ 2 (twoBandSlabMeasure T L₁ L₂ L₃))) :
    let μ := twoBandSlabMeasure T L₁ L₂ L₃
    let K := fun u => switchSlabInput (block hA hP ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ u) h hh hb
    let U := SlabKernel.operator μ (K true)
    let V := SlabKernel.operator μ (K false)
    let L := switchedSlabLog T hA hP hg q hσ h₁ h₂ h₃ h hh hb
    Summable (fun n : ℕ => ‖switchedSlabCycle T hA hP ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb n/(n+1)‖) ∧
      schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i)) = Complex.exp L := by
  intro μ K U V L
  letI := twoBand_slab_basis_countable T L₁ L₂ L₃ b
  have hm := (abs_nonneg g).trans_lt hg
  have hk (u : Bool) : ‖SlabKernel.operator μ (K u)‖ ≤ |g|/m := by
    obtain ⟨hr,hc⟩ := schur_budget hA hP q g hσ h₁ h₂ h₃ u T hm
    obtain ⟨hr',hc'⟩ := switch_slab_budget μ _ h hh hb hr hc
    exact SlabKernel.schur_test _ _ (by positivity) hr' hc'
  have hl : |g|/m < 1 := (div_lt_one hm).mpr hg
  have hpos := div_nonneg (abs_nonneg g) hm.le
  have hr : ‖V‖*‖U‖ < 1 := (mul_le_mul (hk _) (hk _) (norm_nonneg _) hpos).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left hpos hl hl.le)
  have hU := SlabKernel.operator_square_columns μ (K true) b
  have hV := SlabKernel.operator_square_columns μ (K false) b
  have htrace := twoBand_hilbert_schmidt_det_limit b V U (SlabKernel.square_adjoint_columns b V hV) hU hr
  have e (n : ℕ) : schurCycleTrace b V U n =
      switchedSlabCycle T hA hP hm.le q g hσ h₁ h₂ h₃ h hh hb n := schur_cycle_position μ b (K true) (K false) n
  obtain ⟨hs,ht⟩ := htrace
  refine ⟨by simpa only [e] using hs,?_⟩
  have hlim := (twoBand_fredholm_independent_sections b b V U hV hU).comp tendsto_atTop_diagonal
  exact tendsto_nhds_unique hlim (by simpa only [e] using ht)

theorem switched_slab_positive
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) :
    let L := switchedSlabLog T hA hP hg q hσ h₁ h₂ h₃ h hh hb
    Complex.exp L = (Real.exp L.re : ℂ) ∧ 0 < (Complex.exp L).re := by
  intro L
  let C := switchedSlabCycle T hA hP ((abs_nonneg g).trans hg.le) q g hσ h₁ h₂ h₃ h hh hb
  have he (n : ℕ) : conj (C n) = C n :=
    (switched_slab_cycle_real T hA hP _ q g hσ h₁ h₂ h₃ h hh hb hp n).symm
  have hL : conj L = L := by
    change conj (-(∑' n : ℕ, C n / (n+1))) = _
    simp only [map_neg,Complex.conj_tsum,map_div₀,he,map_add,map_natCast,map_one]
    rfl
  have hi : L.im = 0 := by have e := congrArg Complex.im hL; simp at e; linarith
  have hc : (L.re:ℂ) = L := Complex.ext rfl (by simp [hi])
  have hx : Complex.exp L = (Real.exp L.re : ℂ) := by rw [Complex.ofReal_exp,hc]
  exact ⟨hx,hx ▸ Real.exp_pos _⟩

end


theorem switched_slab_log_depth (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i)
    {κ m g : ℝ} (hκ : 0 < κ) (hg : |g| < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, (hr : 0 < r) → r ≤ 1 →
      ∀ {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable A)
        {P : TwoBandPoint → ℝ} (hP : Measurable P) (q : ℝ)
        (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1),
      ‖switchedSlabLog T hA hP hg q (Real.sqrt_pos.mpr (mul_pos hκ hr)) (hL 0) (hL 1) (hL 2) h hh hb‖ ≤
        C*(Real.sqrt r)⁻¹^3 := by
  let μ := twoBandSlabMeasure T (L 0) (L 1) (L 2)
  let ρ := |g|/m
  have hm := (abs_nonneg g).trans_lt hg
  have hrho : 0 ≤ ρ := div_nonneg (abs_nonneg _) hm.le
  have h1 : ρ < 1 := (div_lt_one hm).mpr hg
  have h2 : ρ^2 < 1 := by simpa only [sq] using mul_lt_one_of_nonneg_of_lt_one_left hrho h1 h1.le
  obtain ⟨B,hB,ht⟩ := ordered_torus_periodized_hop_depth L hL hκ g
  let D := μ.real Set.univ*B*ρ
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (measureReal_nonneg) hB) hrho
  refine ⟨D*(1-ρ^2)⁻¹,mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr h2.le)),?_⟩
  intro r hr hr₁ A hA P hP q h hh hb
  let σ := Real.sqrt (κ*r)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hκ hr)
  let K := fun u => block hA hP hm.le q g hσ (hL 0) (hL 1) (hL 2) u
  let S := fun u => switchSlabInput (K u) h hh hb
  let Z := (Real.sqrt r)⁻¹^3
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hs (u : Bool) :
      (∀ x, (∫ z, ‖(S u).val x z‖ ∂μ) ≤ ρ) ∧ (∀ x, (∫ z, ‖(S u).val z x‖ ∂μ) ≤ ρ) := by
    obtain ⟨hr,hc⟩ := schur_budget hA hP q g hσ (hL 0) (hL 1) (hL 2) u T hm
    exact switch_slab_budget μ (K u) h hh hb hr hc
  have hpoint (x y : TwoBandPoint) : ‖(S true).val x y‖ ≤ B*Z := by
    apply (switch_slab_pointwise (K true) h hh hb x y).trans
    change ‖Instantaneous.edge true A P m q g σ _ _ _ x y‖ ≤ B*Z
    rw [Instantaneous.edge,norm_mul,phase_unit,one_mul]
    unfold twoBandSlabHopKernel
    split_ifs
    · change ‖twoBandSlabTemporalFactor true 0 m q x y * twoBandPeriodizedHop A q g σ _ _ _ _ _ _‖ ≤ _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (twoBand_slab_temporal_factor_norm true 0 hm.le q x y)).trans
      exact (ht r hr hr₁ A q y.1 x.2 y.2).2.2
    · simpa only [norm_zero] using mul_nonneg hB hZ
  let c := fun n : ℕ => switchedSlabCycle T hA hP hm.le q g hσ (hL 0) (hL 1) (hL 2) h hh hb n/(n+1)
  have hu (n : ℕ) : ‖c n‖ ≤ (D*Z)*(ρ^2)^n := by
    have H := SlabKernel.closed_cycle_uniform_bound μ (S true) (S false) hrho (mul_nonneg hB hZ)
      (hs true).1 (hs false).1 (hs false).2 hpoint n
    have hd : (1:ℝ) ≤ ‖(n:ℂ)+1‖ := by
      rw [← Nat.cast_one (R:=ℂ),← Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 n
    change ‖_ / ((n:ℂ)+1)‖ ≤ _
    rw [norm_div]
    apply ((div_le_self (norm_nonneg _) hd).trans H).trans_eq
    dsimp only [D]; ring
  have hs' := (summable_geometric_of_lt_one (sq_nonneg ρ) h2).mul_left (D*Z)
  have hn := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hu
  change ‖-(∑' n, c n)‖ ≤ _
  rw [norm_neg]
  apply ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hu hs')).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg ρ) h2]
  ring

/-- One normalization after averaging the depth jointly with the
background. The law may correlate them. The same uniform vacuum bound
works at every charge and allows every fixed extra inverse-depth power. -/
theorem switched_slab_average {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i) {κ m g c : ℝ}
    (hκ : 0 < κ) (hg : |g| < m) (hc : 0 < c) (r : X → ℝ) (hr : Measurable r)
    (htip : ∀ z, 0 < r z) (hmax : ∀ z, r z ≤ 1)
    (hmoment : Integrable (fun z => Real.exp (c/(r z)^3)) μ)
    (A : X → TwoBandPoint → Spatial →L[ℝ] ℝ) (hA : ∀ z, Measurable (A z))
    (P : X → TwoBandPoint → ℝ) (hP : ∀ z, Measurable (P z))
    (hp : ∀ z t k x, A z (t,x+repairTorusMomentum (L 0) (L 1) (L 2) k) = A z (t,x))
    (q : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)
    (n : ℕ) :
    let logZ := fun z => switchedSlabLog T (hA z) (hP z) hg q
      (Real.sqrt_pos.mpr (mul_pos hκ (htip z))) (hL 0) (hL 1) (hL 2) h hh hb
    AEStronglyMeasurable logZ μ →
      Integrable (fun z => (1+(r z)⁻¹)^n * (Complex.exp (logZ z)).re) μ ∧
      Integrable (fun z => Complex.exp (logZ z)) μ ∧ 0 < ∫ z, (Complex.exp (logZ z)).re ∂μ := by
  intro logZ hmeas
  obtain ⟨C,hC,hlog⟩ := switched_slab_log_depth T L hL hκ hg
  have hB (z : X) : (logZ z).re ≤ C*(1+(Real.sqrt (r z))⁻¹^3) := by
    have h' := hlog (r z) (htip z) (hmax z) (hA z) (hP z) q h hh hb
    exact (Complex.re_le_norm _).trans (h'.trans (by nlinarith))
  have hZ := Complex.continuous_exp.comp_aestronglyMeasurable hmeas
  have hx (z : X) := switched_slab_positive T (hA z) (hP z) hg q (Real.sqrt_pos.mpr (mul_pos hκ (htip z)))
    (hL 0) (hL 1) (hL 2) h hh hb (hp z)
  have hpow (z : X) (k : ℕ) : 0 ≤ (1+(r z)⁻¹)^k := pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (htip z).le)) k
  have hbound (k : ℕ) (z : X) : (1+(r z)⁻¹)^k * Real.exp (logZ z).re ≤
      Real.exp (C+((k:ℝ)+C)^2/(4*c))*Real.exp (c/(r z)^3) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB z)) (hpow z k))
    exact ordered_torus_depth_domination hc (htip z) (hmax z) k
  have hi : Integrable (fun z => Complex.exp (logZ z)) μ := by
    apply (hmoment.const_mul _).mono' hZ
    apply ae_of_all; intro z
    simpa only [Complex.norm_exp,pow_zero,one_mul] using hbound 0 z
  refine ⟨?_,hi,?_⟩
  · apply (hmoment.const_mul _).mono' (((measurable_const.add hr.inv).pow_const n).aestronglyMeasurable.mul
      (Complex.continuous_re.comp_aestronglyMeasurable hZ))
    apply ae_of_all; intro z
    change ‖(1+(r z)⁻¹)^n*(Complex.exp (logZ z)).re‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hpow z n),Real.norm_of_nonneg (hx z).2.le,(hx z).1,Complex.ofReal_re]
    exact hbound n z
  · have : (fun z => (Complex.exp (logZ z)).re) = (fun z => Real.exp (logZ z).re) := by
      funext z; rw [(hx z).1,Complex.ofReal_re]
    have hreal : Integrable (fun z => (Complex.exp (logZ z)).re) μ := hi.re
    rw [this] at hreal ⊢
    exact integral_exp_pos hreal


variable {Y : Type*} [MeasurableSpace Y]
theorem switched_slab_cycle_parameter (T : ℝ) (o : ℕ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ u, Measurable (A u))
    {P : Y → TwoBandPoint → ℝ} (hP : Measurable (Function.uncurry P)) (cP : ∀ u, Measurable (P u))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    Measurable (fun u => switchedSlabCycle T (cA u) (cP u) hm q g (hpos u) h₁ h₂ h₃ h hh hb o) := by
  let V := Fin (2*o+2) → TwoBandPoint
  let μ := Measure.pi (fun _ : Fin (2*o+2) => twoBandSlabMeasure T L₁ L₂ L₃)
  letI : IsFiniteMeasure μ := Measure.pi.instIsFiniteMeasure (fun _ : Fin (2*o+2) => twoBandSlabMeasure T L₁ L₂ L₃)
  let edge := fun (u : Y) (v : V) (i : Fin (2*o+2)) =>
    (h (v (i+1)).1:ℂ)*Instantaneous.edge (!(decide (i.val%2=0))) (A u) (P u) m q g (σ u)
      L₁ L₂ L₃ (v i) (v (i+1))
  have he (u : Y) : switchedSlabCycle T (cA u) (cP u) hm q g (hpos u) h₁ h₂ h₃ h hh hb o =
      ∫ v, ∏ i, edge u v i ∂μ := by
    unfold switchedSlabCycle
    rw [SlabKernel.closed_cycle_vertex_integral]
    apply integral_congr_ae (ae_of_all _ fun v => ?_)
    apply Finset.prod_congr rfl; intro i _
    rw [finRotate_succ_apply]
    unfold SlabKernel.cycleSlot
    split_ifs with hi <;> simp [edge,hi,switchSlabInput,block]
  have hf (i : Fin (2*o+2)) : Measurable (fun p : Y × V => edge p.1 p.2 i) := by
    have hv (j : Fin (2*o+2)) : Measurable (fun p : Y × V => p.2 j) := (measurable_pi_apply j).comp measurable_snd
    apply (Complex.continuous_ofReal.measurable.comp (hh.comp (hv _).fst)).mul
    exact edge_parameter (Y:=Y × V) (A:=fun p => A p.1) (P:=fun p => P p.1) _ (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hσ.comp measurable_fst) (fun p => hpos p.1) (hv _) (hv _) m q g h₁ h₂ h₃
  simp_rw [he]
  exact (Finset.measurable_prod Finset.univ (fun i _ => hf i)).stronglyMeasurable.integral_prod_right'.measurable

theorem switched_slab_log_measurable (T : ℝ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ u, Measurable (A u))
    {P : Y → TwoBandPoint → ℝ} (hP : Measurable (Function.uncurry P)) (cP : ∀ u, Measurable (P u))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {m g : ℝ} (hg : |g| < m) (q : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    Measurable (fun u => switchedSlabLog T (cA u) (cP u) hg q (hpos u) h₁ h₂ h₃ h hh hb) := by
  classical
  let C := fun (n : ℕ) (u : Y) => switchedSlabCycle T (cA u) (cP u) ((abs_nonneg g).trans hg.le) q g (hpos u)
    h₁ h₂ h₃ h hh hb n/(n+1)
  have hc (n : ℕ) : Measurable (C n) :=
    (switched_slab_cycle_parameter T n hA cA hP cP hσ hpos _ q g h₁ h₂ h₃ h hh hb).div_const _
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (twoBandSlabMeasure T L₁ L₂ L₃))
  apply Measurable.neg
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (fun s => Finset.measurable_sum s (fun n _ => hc n))
  apply tendsto_pi_nhds.mpr; intro u
  exact (switched_slab_determinant T (cA u) (cP u) hg q (hpos u) h₁ h₂ h₃ h hh hb b).1.of_norm.hasSum

/-- Under a probability law on depths and jointly measurable real
transverse fields and primitives, the complete vacuum determinant has a strictly positive
finite average. Depth and backgrounds may be dependent. -/
theorem switched_slab_joint_vacuum (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i) {κ m g c : ℝ}
    (hκ : 0 < κ) (hg : |g| < m) (hc : 0 < c) (r : Y → ℝ) (hr : Measurable r)
    (htip : ∀ z, 0 < r z) (hmax : ∀ z, r z ≤ 1)
    (hmoment : Integrable (fun z => Real.exp (c/(r z)^3)) μ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Measurable (A z))
    {P : Y → TwoBandPoint → ℝ} (hP : Measurable (Function.uncurry P)) (cP : ∀ z, Measurable (P z))
    (hp : ∀ z t k x, A z (t,x+repairTorusMomentum (L 0) (L 1) (L 2) k) = A z (t,x))
    (q : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (n : ℕ) :
    let logZ := fun z => switchedSlabLog T (cA z) (cP z) hg q
      (Real.sqrt_pos.mpr (mul_pos hκ (htip z))) (hL 0) (hL 1) (hL 2) h hh hb
    Integrable (fun z => (1+(r z)⁻¹)^n * (Complex.exp (logZ z)).re) μ ∧
      Integrable (fun z => Complex.exp (logZ z)) μ ∧ 0 < ∫ z, (Complex.exp (logZ z)).re ∂μ := by
  apply switched_slab_average μ T L hL hκ hg hc r hr htip hmax hmoment A cA P cP hp q h hh hb
  exact (switched_slab_log_measurable T hA cA hP cP (Real.continuous_sqrt.measurable.comp (measurable_const.mul hr))
    _ hg q _ _ _ h hh hb).aestronglyMeasurable

end UV.SectorPlane.Instantaneous

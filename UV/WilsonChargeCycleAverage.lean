import UV.WilsonChargeCycleBudget
import UV.WilsonChargePhysicalLoopOrders
import UV.WilsonChargeOpenProbes
import UV.WilsonChargeAveragedDerivatives

/-! Integration of all marked closed charged paths under one common
geometry and photon law. Photon Fourier momenta have not been expanded. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset Matrix Set UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open Filter
open scoped ENNReal Topology
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {h : Ω→Fin 4→ℝ} {X : Ω→Fin 4→Bool→Torus→ℝ}

private theorem sample_dressed_measurable (m w : ℝ) (hh : ∀ j,Measurable (fun y => h y j))
    (hx : ∀ j b,Measurable (fun t : Ω×Torus => X t.1 j b t.2))
    (q : ℕ) (e : ℝ) (i j : Slot) :
    Measurable (fun y => sampleDressedMark m w (h y) (X y) q e i j) := by
  have F (p : ℕ) (v : ℝ) (u b) : Measurable (fun t : Ω×Torus => phaseMark p v (X t.1 u b t.2)) := by
    change Measurable (fun t : Ω×Torus => (-Complex.I*(X t.1 u b t.2:ℂ))^p *
      Complex.exp ((v:ℂ)*(-Complex.I*(X t.1 u b t.2:ℂ))))
    fun_prop (disch := exact hx u b)
  have B (k : TorusMode) (u v : Fin 4) : Measurable (fun y => freeMultiplier m w (h y) k u v) := by
    apply measurable_inverse_entry (A:=fun y => 1+referenceHop m w (h y) k)
    intro l l'
    simp only [Matrix.add_apply,referenceHop,Matrix.smul_apply,smul_eq_mul,wilsonFreeHop,Matrix.sum_apply,
      Matrix.sub_apply]
    fun_prop (disch := first | apply hh | exact measurable_const)
  have weighted (G : Ω→Slot→Slot→ℂ) (g : ∀ u v,Measurable (fun y => G y u v)) :
      Measurable (fun y => applySpin (freeMultiplier m w (h y)) (G y) i j) :=
    Finset.measurable_sum _ (fun u _ => (B _ _ _).mul (g _ _))
  by_cases z : q=0
  · subst q
    apply weighted (fun y => differenceKernel m w (h y) (fun u b x => phaseMark 0 e (X y u b x)))
    intro u v
    exact (sample_section_measurable id m w hh (F 0 e) u v).sub
      (sample_section_measurable id m w hh (fun _ _ => measurable_const) u v)
  · simp only [sampleDressedMark,if_neg z]
    exact weighted _ (fun u v => sample_section_measurable id m w hh (F q e) u v)

def sampledElectricWord (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ)
    {n : ℕ} (k : Fin (n+2)→Slot) (p : ℕ) (e : ℝ) :=
  placeMarks (fun i q => sampleDressedMark m w h X q e (k i) (k (i+1))) p 0

def sampledAbsoluteWord (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ)
    {n : ℕ} (k : Fin (n+2)→Slot) (p : ℕ) (e : ℝ) :=
  absolutePlacements (fun i q => sampleDressedMark m w h X q e (k i) (k (i+1))) p 0

private theorem words_measurable (m w : ℝ) (hh : ∀ j,Measurable (fun y => h y j))
    (hx : ∀ j b,Measurable (fun t : Ω×Torus => X t.1 j b t.2))
    {n : ℕ} (k : Fin (n+2)→Slot) (p : ℕ) (e : ℝ) (counts : Fin (n+2)→ℕ) :
    let G := fun y i q => sampleDressedMark m w (h y) (X y) q e (k i) (k (i+1))
    Measurable (fun y => placeMarks (G y) p counts) ∧ Measurable (fun y => absolutePlacements (G y) p counts) := by
  intro G
  induction p generalizing counts with
  | zero => exact ⟨Finset.measurable_prod _ fun i _ => sample_dressed_measurable m w hh hx _ _ _ _,
      Finset.measurable_prod _ fun i _ => (sample_dressed_measurable m w hh hx _ _ _ _).norm⟩
  | succ p ih => exact ⟨Finset.measurable_sum _ fun i _ => (ih (Function.update counts i (counts i+1))).1,
      Finset.measurable_sum _ fun i _ => (ih (Function.update counts i (counts i+1))).2⟩

private def pathBudget (C : ℝ) (X : Fin 4→Bool→Torus→ℝ) (n p : ℕ) :=
  ((n+2:ℕ):ℝ)^p*(C*(16+∑ i∈range (p+1),markSize X i))^(n+2)

private theorem budget_integrable (joint : ∀ j b (p : ℕ),MemLp (fun t : Ω×Torus => |X t.1 j b t.2|^p) 2 (μ.prod M))
    {C : ℝ} (hC : 0≤C) (n p : ℕ) : Integrable (fun y => pathBudget C (X y) n p) μ := by
  let D := fun y => C*(16+∑ i∈range (p+1),markSize (X y) i)
  have pos (y) : 0≤D y := mul_nonneg hC (add_nonneg (by norm_num) (sum_nonneg fun i _ => mark_size_pos _ i))
  have mem : MemLp D (n+2:ℕ) μ := ((memLp_const (16:ℝ)).add
    (memLp_finset_sum (range (p+1)) fun i _ => mixed_spatial_budget joint i (n+2))).const_mul C
  have powI : Integrable (fun y => D y^(n+2)) μ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using mem.integrable_norm_pow'
  exact powI.const_mul _

/-- A samplewise charge-independent bound for the sum of absolute placement
terms, taken before any cancellation between placements or Fourier paths. -/
private theorem pathwise_budget {m w C : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,h j∈Icc (1:ℝ) 2) {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b))
    (hx : ∀ j b (p : ℕ),MemLp (fun x => |X j b x|^p) 2 M)
    (bound : ∀ N q, q≤N → ∀ e : ℝ, ‖dressedMark hm hw h (fun j => (hh j).1) mx hx q e‖≤
      C*(16+∑ i∈range (N+1),markSize X i)) (n p : ℕ) (e : ℝ) :
    let word := fun k : Fin (n+2)→Slot => sampledAbsoluteWord m w h X k p e
    Summable word ∧ (∑' k,word k)≤pathBudget C X n p := by
  intro word
  have b := absolute_placement_budget (dressedMark hm hw h (fun j => (hh j).1) mx hx · e) p
    (C*(16+∑ i∈range (p+1),markSize X i))
    (fun q hq => bound p q hq e) p (fun _ : Fin (n+2) => 0) (by simp)
  simpa only [sample_dressed_mark_entry,word,sampledAbsoluteWord,pathBudget] using b

/-- Signed, closed, dressed path sum before averaging, at real electric charge. -/
def electricVisitSum (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ) (n : ℕ) (e : ℝ) : ℂ :=
  ∑' k : Fin (n+2)→Slot,closedVisitPath (dressedKernel m w h (fun j b x => phaseMark 0 e (X j b x))) k

private theorem averaged_cycle {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (hh : ∀ j,Measurable (fun y => h y j)) (box : ∀ y j,h y j∈Icc (1:ℝ) 2)
    (hx : ∀ j b,Measurable (fun q : Ω×Torus => X q.1 j b q.2))
    (joint : ∀ j b (p : ℕ),MemLp (fun q : Ω×Torus => |X q.1 j b q.2|^p) 2 (μ.prod M))
    (good : ∀ᵐ y ∂μ,∀ j b (p : ℕ),MemLp (fun x => |X y j b x|^p) 2 M) (n : ℕ) :
    let V := fun e => ∫ y,electricVisitSum m w (h y) (X y) n e ∂μ
    ContDiff ℝ (⊤:ℕ∞) V ∧ ∀ p e,
      (∑' k : Fin (n+2)→Slot, ∫⁻ y,ENNReal.ofReal (sampledAbsoluteWord m w (h y) (X y) k p e) ∂μ)<⊤ ∧
      iteratedDeriv p V e=∑' k : Fin (n+2)→Slot,∫ y,sampledElectricWord m w (h y) (X y) k p e ∂μ ∧
      (p<n+2 → iteratedDeriv p V 0=0) := by
  classical
  intro V
  let W := fun e y => electricVisitSum m w (h y) (X y) n e
  let F := fun p e (k : Fin (n+2)→Slot) y => sampledElectricWord m w (h y) (X y) k p e
  let A := fun p e (k : Fin (n+2)→Slot) y => sampledAbsoluteWord m w (h y) (X y) k p e
  have mx (y : Ω) (j b) : Measurable (X y j b) := (hx j b).comp (measurable_const.prodMk measurable_id)
  have wf (p e k) : Measurable (F p e k) := (words_measurable m w hh hx k p e 0).1
  have wa (p e k) : Measurable (A p e k) := (words_measurable m w hh hx k p e 0).2
  have maj (p e k y) : ‖F p e k y‖≤A p e k y := place_marks_le_absolute _ 0 p
  have apos (p e k y) := (norm_nonneg _).trans (maj p e k y)
  obtain ⟨C,hC,b⟩ := dressed_uniform_marks hm hw
  let B := fun p y => pathBudget C (X y) n p
  have bi (p) : Integrable (B p) μ := budget_integrable joint hC n p
  have bp (p y) : 0≤B p y := by
    dsimp [B,pathBudget]
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hC
      (add_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_size_pos ..))) _)
  have estimates : ∀ᵐ y ∂μ,∀ p e, Summable (fun k => A p e k y) ∧
      (∑' k,A p e k y)≤B p y ∧
      iteratedDeriv p (fun t => W t y) e=∑' k,F p e k y ∧
      (p<n+2 → iteratedDeriv p (fun t => W t y) 0=0) := by
    filter_upwards [good] with y hy
    intro p e
    have H := pathwise_budget hm hw (h y) (box y) (mx y) hy (b (h y) (box y) (mx y) hy) n p e
    have D := physical_electric_loop_orders hm hw (h y) (fun j => (box y j).1) (mx y) hy n p e
    refine ⟨H.1,H.2,?_,D.2.2⟩
    simpa only [F,sampledElectricWord,sample_dressed_mark_entry] using D.2.1
  have norms : ∀ᵐ y ∂μ,∀ p e,‖iteratedDeriv p (fun t => W t y) e‖≤B p y := by
    filter_upwards [estimates] with y hy
    intro p e
    obtain ⟨sa,bd,der,_⟩ := hy p e
    have sn := sa.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => maj p e k y)
    rw [der]
    exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum (fun k => maj p e k y) sa).trans bd)
  have base (e) : Integrable (W e) μ := by
    apply (bi 0).mono' _ (norms.mono fun y hy => hy 0 e)
    apply aestronglyMeasurable_of_tendsto_ae (u:=atTop)
      (f:=fun (s : Finset (Fin (n+2)→Slot)) y => ∑ k∈s,F 0 e k y)
    · exact fun s => (Finset.measurable_sum s fun k _ => wf 0 e k).aestronglyMeasurable
    · filter_upwards [estimates] with y hy
      obtain ⟨sa,_,der,_⟩ := hy 0 e
      change Tendsto _ atTop (𝓝 (W e y))
      change W e y=_ at der
      rw [der]
      exact (sa.of_norm_bounded (fun k => maj 0 e k y)).hasSum
  have smooth : ∀ᵐ y ∂μ,ContDiff ℝ (⊤:ℕ∞) (fun e => W e y) :=
    good.mono fun y hy => physical_electric_loop_smooth hm hw (h y) (fun j => (box y j).1) (mx y) hy n
  have res := averaged_real_orders W base smooth
    (fun p => ⟨B p,bi p,norms.mono fun y hy => hy p⟩)
  refine ⟨res.1,?_⟩
  intro p e
  have fin : (∑' k,∫⁻ y,ENNReal.ofReal (A p e k y) ∂μ)<⊤ := by
    rw [←lintegral_tsum (μ:=μ) (f:=fun k y => ENNReal.ofReal (A p e k y))
      (fun k => (ENNReal.measurable_ofReal.comp (wa p e k)).aemeasurable)]
    refine (lintegral_mono_ae ?_).trans_lt ((hasFiniteIntegral_iff_ofReal
      (.of_forall fun y => bp p y)).mp (bi p).hasFiniteIntegral)
    filter_upwards [estimates] with y hy
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => apos p e k y) (hy p e).1]
    exact ENNReal.ofReal_le_ofReal (hy p e).2.1
  have fnorm : (∑' k,∫⁻ y,‖F p e k y‖ₑ ∂μ)<⊤ :=
    (ENNReal.tsum_le_tsum fun k => lintegral_mono fun y => by
      simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal (maj p e k y)).trans_lt fin
  refine ⟨fin,?_,?_⟩
  · exact (res.2 p e).2.trans ((integral_congr_ae (estimates.mono fun y hy => (hy p e).2.2.1)).trans
      (integral_tsum (fun k => (wf p e k).aestronglyMeasurable) fnorm.ne))
  · intro small
    rw [(res.2 p 0).2]
    exact (integral_congr_ae (estimates.mono fun y hy => (hy p 0).2.2.2 small)).trans (integral_zero ..)

/-- Each compact g=1 Wilson cycle of length at least two is smooth in the
real electric charge after averaging. Every derivative can be taken under
the common geometry/photon integral and the complete charged Fourier path
sum, with integrable absolute values for the individual labelled placements. -/
theorem marked_return_integrated_cycles {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) (n : ℕ) :
    let μ := ((normalizedReturn d).prod η).prod ν
    let lengths := fun (y : PreparedSample) j => ((y.1.2 j : HopLength):ℝ)
    let V := fun e => ∫ y,electricVisitSum m w (lengths y) (preparedInterval Z y) n e ∂μ
    ContDiff ℝ (⊤:ℕ∞) V ∧ ∀ p e,
      (∑' k : Fin (n+2)→Slot, ∫⁻ y,ENNReal.ofReal
        (sampledAbsoluteWord m w (lengths y) (preparedInterval Z y) k p e) ∂μ)<⊤ ∧
      iteratedDeriv p V e=∑' k : Fin (n+2)→Slot,
        ∫ y,sampledElectricWord m w (lengths y) (preparedInterval Z y) k p e ∂μ ∧
      (p<n+2 → iteratedDeriv p V 0=0) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  obtain ⟨joint,good⟩ := prepared_spatial_moments hd η hZ marg
  exact averaged_cycle hm hw (fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd))
    (fun y j => (y.1.2 j).property) (prepared_interval_measurable hZ) joint good n

end UV.WilsonCharge

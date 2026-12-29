import UV.PhotonLimitTrack

/-! Bounded continuous observables on a compact recording space, pulled back to each photon law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
variable {K:Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem admissible (D:Law) {k:D.Ω→K} (m:Measurable k) (f:C(K,ℝ)):
    MemLp (fun w=>f (k w)) 2 D.μ:=
  memLp_of_bounded (a:= -‖f‖) (b:=‖f‖)
    (ae_of_all _ (fun w=>abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
      (f.norm_coe_le_norm (k w))))) (f.continuous.measurable.comp m).aestronglyMeasurable _

def read (D:Law) {k:D.Ω→K} (m:Measurable k): C(K,ℝ)→ₗ[ℝ] D.H where
  toFun f:=(admissible D m f).toLp _
  map_add' f g:=by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add ..).symm)
    filter_upwards [(admissible D m f).coeFn_toLp,(admissible D m g).coeFn_toLp] with i a b
    rw [Pi.add_apply,a,b]
    rfl
  map_smul' c f:=by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm)
    filter_upwards [(admissible D m f).coeFn_toLp] with i a
    rw [Pi.smul_apply,a]
    rfl

theorem reads (D:Law) {k:D.Ω→K} (m:Measurable k) (f:C(K,ℝ)):
    (read D m f:D.Ω→ℝ)=ᵐ[D.μ] fun t=>f (k t):=(admissible D m f).coeFn_toLp

theorem pull {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] (D:Law) {k:D.Ω→K}
    (m:Measurable k) (f:C(K,ℝ)) {g:ℝ→E} (p:Continuous g):
    (∫ w,g (read D m f w) ∂D.μ)=∫ t,g (f t) ∂D.μ.map k:=by
  rw [integral_map (μ:=D.μ) (f:=fun t=>g (f t)) m.aemeasurable (p.comp f.continuous).aestronglyMeasurable]
  exact integral_congr_ae ((reads D m f).mono fun _ h=>congrArg _ h)

theorem complex_limit {μ:ℕ→Measure K} [∀ i,IsFiniteMeasure (μ i)] {ν:Measure K}
    [IsFiniteMeasure ν] (h:∀ f:C(K,ℝ),Tendsto (fun n=>∫ k,f k ∂μ n) atTop
      (𝓝 (∫ k,f k ∂ν))) {g:K→ℂ} (c:Continuous g):
    Tendsto (fun n=>∫ k,g k ∂μ n) atTop (𝓝 (∫ k,g k ∂ν)):=by
  have a (ρ:Measure K) [IsFiniteMeasure ρ]:(∫ k,g k ∂ρ)=
      Complex.ofReal (∫ k,(g k).re ∂ρ)+Complex.ofReal (∫ k,(g k).im ∂ρ)*Complex.I:=by
    have p:=c.integrable_of_hasCompactSupport (μ:=ρ) (HasCompactSupport.of_compactSpace g)
    have b:(∫ k,(g k).re ∂ρ)=(∫ k,g k ∂ρ).re:=integral_re p
    have d:(∫ k,(g k).im ∂ρ)=(∫ k,g k ∂ρ).im:=integral_im p
    rw [b,d,Complex.re_add_im]
  rw [a ν]
  refine Tendsto.congr (fun n=>(a (μ n)).symm) ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (h ⟨_,Complex.continuous_re.comp c⟩)).add (((Complex.continuous_ofReal.tendsto _).comp
      (h ⟨_,Complex.continuous_im.comp c⟩)).mul_const Complex.I)


end UV.PhotonLimit

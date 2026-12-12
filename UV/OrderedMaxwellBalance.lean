import UV.ContinueOrderedCurrentTranslation
import UV.ContinueOrderedEnvelopeSum

/-! The same translation phases must cancel at the charged vertices in both
channels. The incidence rows are destination minus source, but the actual
Fourier currents carry positive momentum at the source. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped RealInnerProductSpace
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

def wave (k x : OSFourSpace) := Complex.exp (Complex.I*(⟪k,x⟫ : ℂ))

theorem chart_phase (k x : OSFourSpace) :
    chartWave (orderedPhotonChart k).1 (orderedPhotonChart k).2 (orderedPhotonChart x) = wave k x := by
  simp only [chartWave,spatialWave,wave,PiLp.inner_apply,ordered_photon_chart_time,ordered_photon_chart_space,
    RCLike.inner_apply,conj_trivial]
  rw [Fin.sum_univ_succ (fun j => x j*k j),Complex.ofReal_add,mul_add,Complex.exp_add]
  simp only [Complex.ofReal_mul]
  ring

theorem chart_phase_minus (k x : OSFourSpace) :
    chartWave (-(orderedPhotonChart k).1) (-(orderedPhotonChart k).2) (orderedPhotonChart x) = wave (-k) x := by
  have he : (orderedPhotonChart (-k)).2 = -(orderedPhotonChart k).2 := by ext j; simp
  rw [←chart_phase,he]
  rfl

private theorem spatial_translate (P : OrderedTwoBandPath) (x : ℝ × Spatial)
    (ω : ℝ) (p : Spatial) (u : UnitVector Spatial) :
    (P.translate x).spatialCurrent ω p u.val = chartWave ω p x * P.spatialCurrent ω p u.val :=
  translated_current P x ⟨ω,p,.spatial u⟩

private theorem density_translate (P : OrderedTwoBandPath) (x : ℝ × Spatial) (ω : ℝ) (p : Spatial) :
    (P.translate x).density ω p = chartWave ω p x * P.density ω p :=
  translated_current P x ⟨ω,p,.density⟩

theorem sewn_translate (kind : OrderedPhotonKind) (P R : OrderedTwoBandPath) (a : ℝ)
    (q x y : OSFourSpace) :
    kind.sewn a (P.translate (orderedPhotonChart x)) (R.translate (orderedPhotonChart y)) (orderedPhotonChart q) =
      (wave q x * wave (-q) y) * kind.sewn a P R (orderedPhotonChart q) := by
  cases kind
  · simp only [OrderedPhotonKind.sewn,orderedTransverseNumerator,spatial_translate,chart_phase,
      chart_phase_minus,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [OrderedPhotonKind.sewn,density_translate,chart_phase,chart_phase_minus]
    ring

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (s t : E → OrderedGraphVertices n) (B : WilsonIncidenceBasis (groundedNetworkIncidence s t).row)

def external (r : OrderedGraphProbe n) (k : OSFourSpace) : OrderedGraphVertices n → OSFourSpace :=
  match r with
  | .vacuum => 0
  | .pair i j _ _ => wilsonExternalPair i j (-k)

theorem external_total (r : OrderedGraphProbe n) (k : OSFourSpace) : ∑ i, external r k i = 0 := by
  cases r
  · simp [external]
  · exact wilson_external_pair_sum _ _ _

theorem oriented_balance (r : OrderedGraphProbe n) (k : OSFourSpace) (q : B.Chord → OSFourSpace)
    (v : OrderedGraphVertices n) :
    (∑ e, wilsonExternalPair (s e) (t e) (B.flow (r.injection (-k)) q e) v) = external r k v := by
  let F := fun v => ∑ e, wilsonExternalPair (s e) (t e) (B.flow (r.injection (-k)) q e) v
  have hs (i : Fin n) : F (some i) = external r k (some i) := by
    ext j
    have h := congrFun (B.balance (r.injection (-k)) q j) i
    have hcomp : external r k (some i) = r.injection (-k) i := by cases r <;> rfl
    rw [hcomp]
    change (EuclideanSpace.projₗ j (𝕜:=ℝ)) (∑ e, wilsonExternalPair (s e) (t e) (B.flow (r.injection (-k)) q e) (some i)) = _
    rw [map_sum]
    simp only [wilsonExternalPair,wilsonVertexSign,map_smul,smul_eq_mul]
    simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row,groundedNetworkIncidence,smul_eq_mul,mul_comm] using h
  cases v with
  | some i => exact hs i
  | none =>
    have h : (∑ v, F v) = ∑ v, external r k v := by
      unfold F
      rw [sum_comm,external_total]
      exact sum_eq_zero fun _ _ => wilson_external_pair_sum _ _ _
    simp only [Fintype.sum_option,hs] at h
    exact add_right_cancel h

private theorem pair_inner (i j : OrderedGraphVertices n) (k : OSFourSpace)
    (x : OrderedGraphVertices n → OSFourSpace) :
    (∑ v, ⟪wilsonExternalPair i j k v,x v⟫) = ⟪k,x j⟫ - ⟪k,x i⟫ := by
  simp [wilsonExternalPair,wilsonVertexSign,real_inner_smul_left,sub_mul,ite_mul,sum_sub_distrib]

theorem external_translate (r : OrderedGraphProbe n) (P : OrderedGraphVertices n → OrderedTwoBandPath)
    (a : ℝ) (k : OSFourSpace) (x : OrderedGraphVertices n → OSFourSpace) :
    r.factor (fun v => (P v).translate (orderedPhotonChart (x v))) a k =
      Complex.exp (Complex.I*((∑ v, ⟪external r k v,x v⟫ : ℝ):ℂ)) * r.factor P a k := by
  cases r
  · simp [OrderedGraphProbe.factor,external]
  · simp only [OrderedGraphProbe.factor,spatial_translate,chart_phase,chart_phase_minus,external,
      pair_inner,wave,inner_neg_left,Complex.ofReal_add,Complex.ofReal_neg,mul_add,sub_eq_add_neg,neg_neg,
      Complex.exp_add]
    ring

/-- The same Fourier photon currents as in the characteristic function are
evaluated here at the solved tree momentum. No translation or global
volume phase remains, even at self-pairs and repeated electric marks. -/
theorem translate_cancel (kind : E → OrderedPhotonKind) (r : OrderedGraphProbe n)
    (P : OrderedGraphVertices n → OrderedTwoBandPath) (a : ℝ)
    (k : OSFourSpace) (q : B.Chord → OSFourSpace) (x : OrderedGraphVertices n → OSFourSpace) :
    let R := fun v => (P v).translate (orderedPhotonChart (x v))
    r.factor R a k * orderedGraphSewing s t B kind R a (r.injection (-k)) q =
      r.factor P a k * orderedGraphSewing s t B kind P a (r.injection (-k)) q := by
  intro R
  let f := B.flow (r.injection (-k)) q
  have he : (∑ v, ⟪external r k v,x v⟫) =
      ∑ e, (⟪f e,x (t e)⟫-⟪f e,x (s e)⟫) := by
    simp_rw [←oriented_balance s t B r k q,sum_inner]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => pair_inner _ _ _ _
  have hw : (∏ e, wave (f e) (x (s e))*wave (-(f e)) (x (t e))) =
      Complex.exp (-(Complex.I*((∑ v, ⟪external r k v,x v⟫ : ℝ):ℂ))) := by
    rw [he]
    simp only [wave,inner_neg_left,←Complex.exp_add,←Complex.exp_sum,
      Complex.ofReal_sum,mul_sum,←sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by push_cast; ring
  simp only [R,external_translate,orderedGraphSewing,sewn_translate]
  rw [prod_mul_distrib,hw]
  rw [mul_mul_mul_comm,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

end UV.OrderedMaxwell

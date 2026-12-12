import UV.WilsonSmoothHistory

/-! Integrated relative normalization and removal of the Fourier
regulator in the induced finite-volume partition. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set Filter UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology ComplexConjugate

def cutoff (m w g e : ℝ) (L : Bare.Law) (s : Finset TorusMode) (y : PreparedSample) :=
  weightAt (fun i : s => i.val) L y m w g e

variable {d m w : ℝ} {hm : 0<m} {hw : 0≤w}
  {L : Bare.Law} {W : Bare.Weight} {S : Bare.Propagator}

theorem free_ratio (hm : 0<m) (hw : 0≤w) (L : Bare.Law) :
    ∀ᵐ y ∂L.μ, ∀ (s : Finset TorusMode) (e : ℝ),cutoff m w 0 e L s y=1 := by
  filter_upwards [Bare.good L] with y hy
  intro s e
  simp [cutoff,cutoff_eq L y hy hm hw,sampleWeight,regularizedDet]

set_option maxHeartbeats 600000 in
theorem cutoff_partition (p : Bare.physical hm hw L W S) (e : ℝ) :
    weightLower m w ≤ Bare.partition L W e ∧ Bare.partition L W e ≤ weightUpper m w ∧
    Tendsto (fun s => ∫ y,(cutoff m w 1 e L s y).re ∂L.μ) atTop (𝓝 (Bare.partition L W e)) := by
  let F := preparedPhase e L.Z
  have hlen (j : Fin 4) : Measurable (fun y => Bare.h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have hF := prepared_phase_measurable e L.Z L.hZ
  have unit (y j x) : ‖F y j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (y j x) : F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (Bare.h y j))) :=
    (phase_mark_zero_conj ..).symm
  obtain ⟨P,ht,_,_,_,hl,hu,_,conv⟩ := measured_partition hm hw (g:=1)
    ⟨zero_le_one,le_rfl⟩ L.μ Bare.h hlen Bare.box F hF unit rev
  have eq : P=W e := by
    funext y
    obtain ⟨_,hs,_,_,_,_,hW⟩ := p e y
    apply Complex.ofReal_injective
    exact (tendsto_nhds_unique (ht y) (measured_fredholm_limit m w 1 (Bare.h y) (F y) hs)).trans hW.symm
  subst P
  refine ⟨hl,hu,conv.congr fun s => ?_⟩
  apply integral_congr_ae
  exact (Bare.good L).mono fun y a => congrArg Complex.re (cutoff_eq L y a hm hw 1 e s).symm

/-- Specialization to the normalized real preparation. The input
smooth probability density can be replaced by any such density nonzero
at the midpoint. Both electromagnetic and visit-order families are
evaluated using the very same length, depth and photon preparation. -/
theorem induced_charged_source (hd : 0<d) (hm : 0<m) (hw : 0≤w) (u : Density)
    (norm : ∫ h,u.f h=1) :
    FixedVisits d m w u ∧ ElectricOrders d m w u ∧
    ∃ (L : Bare.Law) (W : Bare.Weight) (S : Bare.Propagator),
      L.d=d ∧ L.η=u.law ∧
      (∀ F : (Fin 4→ℝ)→ℂ,Measurable F →
        (∫ t,F (fun j => (t j:ℝ)) ∂L.η)=∫ h,u.productDensity h • F h) ∧
      Realizes m w L W ∧ Bare.physical hm hw L W S ∧ Bare.Agreement m w L W S ∧
      (∀ᵐ y ∂L.μ, ∀ s e,cutoff m w 0 e L s y=1) ∧
      Bare.partition L W 0=(2*Real.pi)^4*ElectricGraph.normalization m w (fun _ => u.f) ∧
      ∀ e, Integrable (W e) L.μ ∧ 0<Bare.partition L W e ∧
        weightLower m w ≤ Bare.partition L W e ∧ Bare.partition L W e ≤ weightUpper m w ∧
        Tendsto (fun s => ∫ y,(cutoff m w 1 e L s y).re ∂L.μ) atTop (𝓝 (Bare.partition L W e)) := by
  obtain ⟨v,el,L,W,S,dep,len,r,p,agree,zero,int⟩ := induced_graphs hd hm hw u
  refine ⟨v,el,L,W,S,dep,len,?_,r,p,agree,free_ratio hm hw L,?_,
    fun e => ⟨(int e).1,(int e).2,cutoff_partition p e⟩⟩
  · rw [len]; exact fun F h => u.iid norm F h
  · rw [zero,u.mass_real norm,inv_inv]

end UV.WilsonCharge.Chart

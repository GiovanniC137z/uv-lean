import UV.FixedTransfer
import UV.ContinueHeatMaxwellNativeTrace
import UV.ContinuationSectorPlane

/-! The two Ward probes on one Euclidean plane. Only nonzero momenta
are used. F need not have a value prescribed at the origin. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

abbrev Vertex := DiracMomentum → DiracMomentum → Fin 4 → DiracMatrix

def invLine (F : ℝ → ℝ) (m : ℝ) (k : DiracMomentum) : DiracMatrix :=
  (F (‖k‖^2) : ℂ)⁻¹ • freeDiracSymbol m k

def line (F : ℝ → ℝ) (m : ℝ) (k : DiracMomentum) : DiracMatrix :=
  (F (‖k‖^2) : ℂ) • freeDiracPropagator m k

def Compatible (F : ℝ → ℝ) (m : ℝ) (G : Vertex) : Prop :=
  ∀ p k : DiracMomentum, p ≠ 0 → k ≠ 0 →
    transferVertexContraction G (p-k) p k = invLine F m p - invLine F m k

def component (F : ℝ → ℝ) (m e : ℝ) (G : Vertex) (k l : DiracMomentum)
    (i j : Fin 4) : ℂ :=
  (-(e^2) : ℂ) * Matrix.trace ((G l k i * line F m k)*(G k l j * line F m l))

def probe (F : ℝ → ℝ) (m e : ℝ) (G : Vertex) (v k l : DiracMomentum) : ℂ :=
  ∑ i, ∑ j, (v i : ℂ) * (v j : ℂ) * component F m e G k l i j

theorem probe_trace (F : ℝ → ℝ) (m e : ℝ) (G : Vertex) (v k l : DiracMomentum) :
    probe F m e G v k l = (-(e^2) : ℂ) * Matrix.trace
      ((transferVertexContraction G v l k * line F m k) *
        (transferVertexContraction G v k l * line F m l)) := by
  unfold probe transferVertexContraction component
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {F : ℝ → ℝ} {m : ℝ} {G : Vertex} {k : DiracMomentum}

theorem tangent_line (hw : Compatible F m G) (hk : k ≠ 0) (hf : F (‖k‖^2) ≠ 0)
    (hd : DifferentiableAt ℝ F (‖k‖^2))
    (hc : ∀ i, ContinuousAt (fun q : DiracMomentum × DiracMomentum => G q.1 q.2 i) (k,k))
    (v : DiracMomentum) (hv : ⟪k,v⟫ = 0) :
    transferVertexContraction G v k k * line F m k =
      (Complex.I • diracSlash v) * freeDiracPropagator m k := by
  let p (t : ℝ) := k + t • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add k
  have hn : HasDerivAt (fun t => ‖p t‖^2) 0 0 := by
    simpa [p,hv,real_inner_comm v k] using hp.norm_sq
  have hp0 : p 0 = k := by simp [p]
  have hF : HasDerivAt (fun t => F (‖p t‖^2)) 0 0 := by
    have h' : DifferentiableAt ℝ F (‖p 0‖^2) := by rwa [hp0]
    simpa using h'.hasDerivAt.comp (0:ℝ) hn
  have hD : HasDerivAt (fun t => freeDiracSymbol m (p t)) (Complex.I • diracSlash v) 0 := by
    have h : (fun t => freeDiracSymbol m (p t)) =
        fun t : ℝ => freeDiracSymbol m k + t • (Complex.I • diracSlash v) := by
      ext t i j
      simp [p,freeDiracSymbol,diracSlash_add,diracSlash_real_smul,Complex.real_smul]
      ring
    rw [h]
    simpa only [one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (Complex.I • diracSlash v)).const_add (freeDiracSymbol m k)
  have hI : HasDerivAt (fun t => invLine F m (p t))
      ((F (‖k‖^2) : ℂ)⁻¹ • (Complex.I • diracSlash v)) 0 := by
    have ht := (hF.inv (by simpa [hp0] using hf)).ofReal_comp.fun_smul hD
    simpa [invLine,Function.comp_def,hp0] using ht
  have hg : ContinuousAt (fun t => transferVertexContraction G v (p t) k) 0 := by
    apply tendsto_finset_sum
    intro i _
    have hq : ContinuousAt (fun q : DiracMomentum × DiracMomentum => G q.1 q.2 i) (p 0,k) :=
      hp0.symm ▸ hc i
    exact tendsto_const_nhds.smul (hq.tendsto.comp (hp.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds))
  have hq : Tendsto (fun t => transferVertexContraction G v (p t) k)
      (𝓝[≠] (0:ℝ)) (𝓝 ((F (‖k‖^2) : ℂ)⁻¹ • (Complex.I • diracSlash v))) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hI).congr'
    have hne : ∀ᶠ t in 𝓝[≠] (0:ℝ), p t ≠ 0 :=
      (hp.continuousAt.eventually_ne (by rwa [hp0])).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hne] with t ht hpt
    have htn : t ≠ 0 := ht
    simp only [slope_def_module, sub_zero, hp0, ← hw _ _ hpt hk]
    have h : transferVertexContraction G (p t-k) (p t) k =
        t • transferVertexContraction G v (p t) k := by
      rw [← IsScalarTower.algebraMap_smul ℂ t]
      simp [transferVertexContraction,p,Finset.smul_sum,mul_smul]
    rw [h, inv_smul_smul₀ htn]
  have he := tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds) hq
  rw [hp0] at he
  rw [he,line,smul_mul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hf),one_smul]

theorem tangent_probe (hw : Compatible F m G) (hm : 0 < m) (hk : k ≠ 0)
    (hf : F (‖k‖^2) ≠ 0) (hd : DifferentiableAt ℝ F (‖k‖^2))
    (hc : ∀ i, ContinuousAt (fun q : DiracMomentum × DiracMomentum => G q.1 q.2 i) (k,k))
    (e : ℝ) (v : UnitVector DiracMomentum) (hv : ⟪k,v.val⟫ = 0) :
    probe F m e G v.val k k = ((4*e^2 / (‖k‖^2+m^2) : ℝ) : ℂ) := by
  rw [probe_trace,tangent_line hw hk hf hd hc _ hv,mul_assoc,Matrix.trace_mul_comm,
    ←mul_assoc (freeDiracPropagator m k) (Complex.I • diracSlash v.val),
    mul_assoc (freeDiracPropagator m k * (Complex.I • diracSlash v.val)),
    HeatMaxwell.heat_native_bubble,hv,v.property,real_inner_self_eq_norm_sq]
  have h : ((‖k‖^2+m^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : ‖k‖^2+m^2 ≠ 0)
  push_cast at h ⊢
  field_simp
  ring

end UV.SectorPlane.RadialWard

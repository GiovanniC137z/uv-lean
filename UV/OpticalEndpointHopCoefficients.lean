import UV.OpticalEndpointHopResolve

/-! The iterated onsite coefficients are actual finite-dimensional integrals with all hop times unresolved. Their scalar geometric bound includes both signs of the field. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open Flow
variable {V:ℝ→ℂ}


def jet (V:ℝ→ℂ) (j:Bool) (s:ℝ) (n:ℕ) (i:Bool) (t:ℝ) :=
  ∫ x,M.rawString V j s n x i t ∂M.visitTimes n

theorem jet_m (v:Continuous V) (j:Bool) (s:ℝ) (n:ℕ) (i:Bool) :
    Measurable (M.jet V j s n i) := by
  have c:Measurable (fun u:ℝ × (Fin n→ℝ)=>M.rawString V j s n u.2 i u.1) :=
    M.string_m (w:=fun _=>V) (v.measurable.comp measurable_snd)
      measurable_const i j measurable_snd measurable_fst
  exact (c.stronglyMeasurable.integral_prod_right' (ν:=M.visitTimes n)).measurable

theorem string_integrable (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|)
    (j:Bool) (s:ℝ) (n:ℕ) (i:Bool) (t:ℝ) :
    Integrable (fun x=>M.rawString V j s n x i t) (M.visitTimes n) ∧
    (∫⁻ x,‖M.rawString V j s n x i t‖ₑ ∂M.visitTimes n)≤M.durationMass n := by
  have m:Measurable (fun x=>M.rawString V j s n x i t) :=
    M.string_m (w:=fun _=>V) (v.measurable.comp measurable_snd)
      measurable_const i j measurable_id measurable_const
  have h:(∫⁻ x,‖M.rawString V j s n x i t‖ₑ ∂M.visitTimes n)≤M.durationMass n := by
    apply lintegral_mono
    intro x
    dsimp only
    rw [←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (M.string_bound b _ _ _ _ _ _)
  have c:M.durationMass n<⊤:=by
    cases n with
    | zero=>simp [duration_zero]
    | succ n=>exact (M.geometric n).trans_lt ENNReal.ofReal_lt_top
  exact ⟨⟨m.aestronglyMeasurable,h.trans_lt c⟩,h⟩

theorem jet_bound (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (j:Bool) (s:ℝ)
    (n:ℕ) (i:Bool) (t:ℝ) :
    ‖M.jet V j s n i t‖≤(M.durationMass n).toReal := by
  obtain ⟨a,h⟩:=M.string_integrable v b j s n i t
  have c:M.durationMass n<⊤:=by
    cases n with
    | zero=>simp [duration_zero]
    | succ n=>exact (M.geometric n).trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_norm_eq_lintegral_enorm a] at h
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_toReal c.ne];exact h)

theorem jet_zero (V:ℝ→ℂ) (j:Bool) (s:ℝ) (i:Bool) (t:ℝ) :
    M.jet V j s 0 i t=if i=j then M.bareSlot i t s else 0 := by
  simp [jet,rawString,visitTimes,tuples,Measure.pi_empty_univ,Measure.real]

theorem jet_succ (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (j:Bool) (s:ℝ)
    (n:ℕ) (i:Bool) (t:ℝ) :
    M.jet V j s (n+1) i t=M.extend V (M.jet V j s n) i t := by
  let a:=(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>M.slab) 0).symm
  let f:=fun x=>M.rawString V j s (n+1) x i t
  have h:Integrable f (M.visitTimes (n+1)):=(M.string_integrable v b _ _ _ _ _).1
  let u:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm
  have q:Integrable (f ∘ u) (M.slab.prod (M.visitTimes n)):=
    (a.integrable_comp_emb u.measurableEmbedding).mpr h
  change (∫ x,f x ∂M.visitTimes (n+1))=_
  rw [←a.integral_comp' f]
  refine (integral_prod (f ∘ u) q).trans ?_
  apply integral_congr_ae
  filter_upwards with r
  rw [jet,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,u,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Equiv.coe_fn_mk,Function.comp_apply,rawString,Fin.cons_zero,
    Function.comp_def,Fin.cons_succ]
  rfl

end Model

end UV.OpticalMoment

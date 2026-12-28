import UV.ZeroBoxRate
import UV.CTFinishChains
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integrate the continuous geometric-time momentum first. The envelope may move with both translated carrier frequencies. Only its mass and the spatial integrals must be uniform. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

def freq (F : RootMomentum → ℂ) (p : Spatial) := ∫ t : ℝ,F (t,p)

structure Raw (A : ℝ) (F : RootMomentum → ℂ) : Prop where
  meas : Measurable F
  joint : Integrable F
  total : (∫ z,‖F z‖) ≤ A
  grid : ∀ d : ℝ,0<d → d≤1 → ∀ a : Spatial,
    Integrable (fun z : RootMomentum => F (z.1,floorAt d z.2+a)) ∧
      (∫ z : RootMomentum,‖F (z.1,floorAt d z.2+a)‖)≤A
  control : ∃ b : ℝ → ℝ,Integrable b ∧ (∫ t,b t)≤A ∧ ∀ t p,‖F (t,p)‖≤b t

variable {A B : ℝ} {F G : RootMomentum → ℂ}

theorem abs_slice (h : Integrable F) (ht : (∫ z,‖F z‖)≤A) :
    Integrable (freq F) ∧ (∫ p,‖freq F p‖)≤A := by
  refine ⟨h.integral_prod_right,?_⟩
  apply (integral_mono h.integral_prod_right.norm h.integral_norm_prod_right
    (fun _ => norm_integral_le_integral_norm _)).trans
  rwa [← integral_prod_symm _ h.norm]

theorem Raw.sampled (h : Raw A F) : Sampled A (freq F) ∧ ∀ p,‖freq F p‖≤A := by
  have hi := abs_slice h.joint h.total
  refine ⟨⟨h.meas.stronglyMeasurable.integral_prod_left'.measurable,hi.1,hi.2,?_⟩,?_⟩
  · intro d hd hd' a
    obtain ⟨hv,hA⟩ := h.grid d hd hd' a
    exact abs_slice hv hA
  obtain ⟨b,hb,ht,he⟩ := h.control
  intro p
  have hi' : Integrable (fun t => F (t,p)) := hb.mono'
    (h.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun t => he t p)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hi'.norm hb (fun t => he t p)).trans ht)

theorem Raw.fibre (h : Raw A F) (p : Spatial) : Integrable (fun t => F (t,p)) := by
  obtain ⟨b,hb,_,he⟩ := h.control
  exact hb.mono' (h.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun t => he t p)

theorem Raw.continuous_slope (h : Raw A F) (k : Raw B G) (i : Fin 3)
    (he : ∀ (z : RootMomentum) (t : ℝ),
      HasDerivAt (fun b : ℝ => F (z+b • ((0,(axis i).val) : RootMomentum)))
        (G (z+t • ((0,(axis i).val) : RootMomentum))) t) :
    Slope i (freq F) (freq G) := by
  intro x t
  obtain ⟨b,hb,_,hw⟩ := k.control
  let y := fun t : ℝ => x+t • (axis i).val
  have hs (u) (s) : HasDerivAt (fun a => F (u,y a)) (G (u,y s)) s := by
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] using he (u,x) s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun t u => F (u,y t)) (F':=fun t u => G (u,y t)) (x₀:=t)
    (bound:=b) zero_lt_one (.of_forall fun a => (h.fibre _).1) (h.fibre _)
    (k.fibre _).1 (ae_of_all _ fun _ _ _ => hw _ _) hb
    (ae_of_all _ fun u s _ => hs u s)).2

theorem Raw.plus (h : Raw A F) (k : Raw B G) : Raw (A+B) (fun z => F z+G z) := by
  have bound {f g : RootMomentum → ℂ} (hf : Integrable f) (hg : Integrable g)
      (ha : (∫ p,‖f p‖)≤A) (hb : (∫ p,‖g p‖)≤B) :
      (∫ p,‖f p+g p‖)≤A+B := by
    apply (integral_mono (hf.add hg).norm (hf.norm.add hg.norm)
      (fun x => norm_add_le _ _)).trans
    simp only [Pi.add_apply,integral_add hf.norm hg.norm]
    exact add_le_add ha hb
  refine ⟨h.meas.add k.meas,h.joint.add k.joint,bound h.joint k.joint h.total k.total,?_,?_⟩
  · intro d hd hd' a
    obtain ⟨i,hi⟩ := h.grid _ hd hd' a
    obtain ⟨j,hj⟩ := k.grid _ hd hd' a
    exact ⟨i.add j,bound i j hi hj⟩
  obtain ⟨u,hu,hi,he⟩ := h.control
  obtain ⟨v,hv,hj,hf⟩ := k.control
  refine ⟨fun t => u t+v t,hu.add hv,?_,fun t p =>
    (norm_add_le ..).trans (add_le_add (he t p) (hf t p))⟩
  rw [integral_add hu hv]
  exact add_le_add hi hj

theorem Raw.scale (h : Raw A F) {u : ℂ} (hu : ‖u‖≤B) :
    Raw (B*A) (fun z => u • F z) := by
  have bound {f : RootMomentum → ℂ} (_hf : Integrable f) (ha : (∫ p,‖f p‖)≤A) :
      (∫ p,‖u • f p‖)≤B*A := by
    simp only [norm_smul,integral_const_mul]
    exact mul_le_mul hu ha (integral_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans hu)
  refine ⟨measurable_const.smul h.meas,h.joint.const_mul u,bound h.joint h.total,?_,?_⟩
  · intro d hd hd' a
    obtain ⟨i,hi⟩ := h.grid _ hd hd' a
    exact ⟨i.const_mul u,bound i hi⟩
  obtain ⟨v,hv,hi,he⟩ := h.control
  refine ⟨fun t => B*v t,hv.const_mul B,?_,fun t p => ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi ((norm_nonneg _).trans hu)
  rw [norm_smul]
  exact mul_le_mul hu (he t p) (norm_nonneg _) ((norm_nonneg _).trans hu)

end UV.BoxLimit
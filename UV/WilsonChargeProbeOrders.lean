import UV.WilsonChargeProbeCut

/-! Charge derivatives of finite charged probe minors through a bordered
Fredholm determinant, with polynomial moment bounds for the same sample. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Finset Matrix Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal
private abbrev M := normalizedTorusVolume
private abbrev Slot := FourierSpinSlot
variable {J : Type*} [Fintype J] [DecidableEq J]

def padSource (J : Type*) : TraceKernel Slot→L[ℂ]TraceKernel (Slot⊕J) :=
  (ContinuousLinearMap.fst ℂ ℂ (HSKernel Slot)).prod ((padKernel Slot J).comp (ContinuousLinearMap.snd ℂ ℂ (HSKernel Slot)))

def probeOffset {m w : ℝ} (hm : 0<m) (hw : 0≤w) (u v : J→ChargedSpace) : TraceKernel (Slot⊕J) :=
  (-(Fintype.card J:ℂ),probeBorder u (fun j => principalDivision hm hw (v j)))

private theorem border_affine {m w : ℝ} (hm : 0<m) (hw : 0≤w) (u v : J→ChargedSpace) (a : TraceKernel Slot) :
    borderedSource hm hw u v a=padSource J a+probeOffset hm hw u v := by rfl

theorem marked_probe_orders {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (u v : J→ChargedSpace) :
    ∃ K : ℝ,0≤K ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
      ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
        (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M),
      let F := fun (e : ℝ) j b x => phaseMark 0 e (X j b x)
      (∀ s e,IsUnit (measuredMatrix s m w g h (F e))) →
      let N := fun e => restoredHS (borderedSource hm hw u v (physicalSource m w g h meas mom 0 e))
      let Ncut := fun s e => sampleWeight s m w g h (F e)*cutMinor s m w g h (F e) u v
      ContDiff ℝ (⊤:ℕ∞) N ∧ (∀ s,ContDiff ℝ (⊤:ℕ∞) (Ncut s)) ∧
      ∀ (n : ℕ) (e : ℝ),
        (∀ s,‖iteratedDeriv n (Ncut s) e‖≤responseMajorant K X n) ∧
        ‖iteratedDeriv n N e‖≤responseMajorant K X n ∧
        Tendsto (fun s => iteratedDeriv n (Ncut s) e) atTop (𝓝 (iteratedDeriv n N e)) := by
  obtain ⟨C,hC,bd⟩ := mark_norm_budget m w g
  let L := padSource J
  let o := probeOffset hm hw u v
  let K := ‖L‖*C+‖o‖
  have k0 : 0≤K := add_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _)
  refine ⟨K,k0,?_⟩
  intro h hh X meas mom F unit N Ncut
  let S := physicalSource m w g h meas mom
  let Y := fun n e => L (S n e)+(if n=0 then o else 0)
  have base (e) : Y 0 e=borderedSource hm hw u v (S 0 e) := by simp [Y,L,o,border_affine]
  have der (n : ℕ) (e : ℝ) : HasDerivAt (Y n) (Y (n+1) e) e := by
    have ds := (trace_derivative m w g h meas mom n e).prodMk (charge_kernel_derivative m w g h meas mom n e)
    have step : HasDerivAt (fun t => L (S n t)) (L (S (n+1) e)) e :=
      (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e ds
    simpa only [Y,Nat.succ_ne_zero,if_false,add_zero] using step.add_const (if n=0 then o else 0)
  have marks (n : ℕ) : iteratedDeriv n (Y 0)=Y n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun e => (der n e).deriv
  have sm : ContDiff ℝ (⊤:ℕ∞) (Y 0) := contDiff_of_differentiable_iteratedDeriv (fun n _ => by
    rw [marks]; exact fun e => (der n e).differentiableAt)
  have bound (n : ℕ) (e : ℝ) : ‖iteratedDeriv n (Y 0) e‖≤K*markSize X n := by
    rw [marks]
    have first := (L.le_opNorm (S n e)).trans (mul_le_mul_of_nonneg_left (bd h hh meas mom n e) (norm_nonneg L))
    by_cases hn : n=0
    · subst n; simp only [mark_size_zero] at first ⊢
      apply (norm_add_le ..).trans
      simp only [if_true]
      dsimp [K]; nlinarith only [first,norm_nonneg o]
    · simp only [Y,hn,if_false,add_zero]
      apply first.trans
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg o)) (mark_size_pos _ _)
  have eqN : N=restoredHS ∘ Y 0 := funext fun e => congrArg restoredHS (base e).symm
  have eqC (s) : Ncut s = restoredCut (probeBox J s) ∘ Y 0 := by
    funext e
    rw [Function.comp_apply,base]
    exact (bordered_cut_weight hm hw h u v (F e) (S 0 e) rfl (charge_weight_entry m w g h meas mom e) s (unit s e)).symm
  rw [eqN]
  refine ⟨(smooth_restored_weight sm).1,fun s => (eqC s).symm ▸ ((cut_regular _).restrict_scalars ℝ).comp sm,?_⟩
  intro n e
  have est := real_charge_cauchy_bound sm e n (fun k => bound k e)
  simp only [mark_size_zero] at est
  refine ⟨fun s => (eqC s).symm ▸ est.1 (probeBox J s),est.2,?_⟩
  apply ((((smooth_restored_weight sm).2.2 n).tendsto_at (a:=e) (mem_univ _)).comp (probe_exhaust (J:=J))).congr
  exact fun s => congrArg (fun f : ℝ→ℂ => iteratedDeriv n f e) (eqC s).symm

end UV.WilsonCharge

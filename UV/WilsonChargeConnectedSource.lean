import UV.WilsonChargeLogJets
import UV.WilsonChargeWeightDerivative

/-! Connected electric derivatives of the actual ratio to the free charged
Fredholm weight, including the displaced and crossed one-visit terms. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology ComplexConjugate
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume

private def crossFunctional (a : HSKernel Slot) : HSKernel Slot →L[ℂ] ℂ :=
  let v : HSKernel Slot := ⟨fun q => conj (matrixEntry a q.2 q.1),memℓp_gen
    (by simpa using (matrix_entry_square a).prod_symm)⟩
  innerSL ℂ v

private theorem crossFunctional_apply (a b : HSKernel Slot) :
    crossFunctional a b=crossedTrace (matrixEntry a) (matrixEntry b) := by
  change inner ℂ _ b=_
  rw [lp.inner_eq_tsum]
  let f := fun q : Slot×Slot => matrixEntry a q.1 q.2 * matrixEntry b q.2 q.1
  refine Eq.trans (b := ∑' q, f ((Equiv.prodComm Slot Slot) q)) (tsum_congr ?_) ((Equiv.prodComm Slot Slot).tsum_eq f)
  rintro ⟨i,j⟩
  change inner ℂ (conj (matrixEntry a j i)) (matrixEntry b i j) = matrixEntry a j i * matrixEntry b i j
  simp [RCLike.inner_apply,mul_comm]

private theorem tower_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ→ℝ→E) (step : ∀ j e,HasDerivAt (a j) (a (j+1) e) e) :
    ContDiff ℝ (⊤:ℕ∞) (a 0) ∧ ∀ j,iteratedDeriv j (a 0)=a j := by
  have eq (j : ℕ) : iteratedDeriv j (a 0)=a j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iteratedDeriv_succ,ih]; exact funext fun e => (step j e).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun j _ => ?_),eq⟩
  rw [eq]; exact fun e => (step j e).differentiableAt

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 M)

private theorem exp_ratio (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (e : ℝ) :
    let a := dressedMark hm hw h hh mx mom
    let A := chargeKernelMark m w 1 h mx mom
    let tr := chargeTraceMark m w 1 h X
    chargeWeight m w 1 h mx mom e/(wilsonZeroPhotonWeight m w h:ℂ) =
      Complex.exp (tr 0 e-tr 0 0-crossFunctional (A 0 0) (a 0 e))*hsDet (a 0 e) := by
  intro a A tr
  let F := fun j b x => phaseMark 0 e (X j b x)
  have fm (j b) : Measurable (F j b) := by
    change Measurable (fun x => (-Complex.I*(X j b x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(X j b x:ℂ))))
    fun_prop (disch := apply mx)
  have un (j b x) : ‖F j b x‖=1 := by simp [F,phase_mark_norm]
  have back (j x) : F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j))) := by
    simp only [F,rev,phase_mark_zero_conj]
  obtain ⟨ha,hy,H⟩ := physical_determinant_factor hm hw h hh F fm un back
  have entry (t : ℝ) : matrixEntry (A 0 t)=sampleSection id m w h (fun j b x => phaseMark 0 t (X j b x)) := by
    rw [show matrixEntry (A 0 t)=_ from charge_weight_entry m w 1 h mx mom t]
    funext i j
    simp [chargedKernel]
  have free : (fun j b x => phaseMark 0 0 (X j b x))=fun _ _ _ => 1 := by funext j b x; simp [phaseMark]
  have hi (j b) : Integrable (F j b) M := Integrable.of_bound (fm j b).aestronglyMeasurable 1 (.of_forall fun x => (un j b x).le)
  simp only [chargeWeight,chargeTraceMark,A,tr,Complex.ofReal_one,one_mul,crossFunctional_apply,hsDet,
    entry,free,dressed_unmarked_entry,a]
  rw [first_trace_sub m w h F hi] at H
  exact H

/-- The one-visit subtraction and the signed multi-visit contribution at physical order p. -/
def connectedElectricJet (p : ℕ) : ℂ :=
    let a := dressedMark hm hw h hh mx mom
    let A := chargeKernelMark m w 1 h mx mom
    let tr := chargeTraceMark m w 1 h X
    (tr p 0-(if p=0 then tr 0 0 else 0)-crossedTrace (matrixEntry (A 0 0)) (matrixEntry (a p 0)))+
        ∑ c : OrderedFinpartition p, ∑ σ : Equiv.Perm (Fin c.length),
          cycleSeries Slot c.length (fun j => a (c.partSize (σ j)) 0)

/-- At zero physical charge each ordered partition contributes its
permuted marked trace with the signed cyclic factor. The order-p
one-visit term retains the displaced trace and the crossed free trace. -/
theorem physical_connected_electric_orders
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (p : ℕ) :
    iteratedDeriv p (fun e => Complex.log (chargeWeight m w 1 h mx mom e/(wilsonZeroPhotonWeight m w h:ℂ))) 0 =
      connectedElectricJet hm hw h hh mx mom p := by
  let a := dressedMark hm hw h hh mx mom
  let A := chargeKernelMark m w 1 h mx mom
  let tr := chargeTraceMark m w 1 h X
  let ratio := fun e => chargeWeight m w 1 h mx mom e/(wilsonZeroPhotonWeight m w h:ℂ)
  change iteratedDeriv p (fun e => Complex.log (ratio e)) 0 = _
  let c := fun (p : ℕ) (e : ℝ) => tr p e-(if p=0 then tr 0 0 else 0)-crossFunctional (A 0 0) (a p e)
  have sa := tower_smooth a (dressed_mark_deriv hm hw h hh mx mom)
  have sc := tower_smooth c (by
    intro j e
    have t := (trace_derivative m w 1 h mx mom j e).sub_const (if j=0 then tr 0 0 else 0)
    have cr := ((crossFunctional (A 0 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e
      (dressed_mark_deriv hm hw h hh mx mom j e)
    simpa only [c,Nat.succ_ne_zero,if_false,sub_zero] using t.sub cr)
  have a0 : a 0 0=0 := by simp [a,dressedMark]
  have c0 : c 0 0=0 := by simp [c,a0]
  have hr := log_hs_series (I:=Slot)
  let L := fun e => Complex.log (hsDet (a 0 e))
  have lc : ContDiffAt ℝ p L 0 := (by rw [a0]; exact hr.analyticAt.contDiffAt : ContDiffAt ℝ p (fun u => Complex.log (hsDet u)) (a 0 0)).comp 0
    ((contDiff_infty.mp sa.1 p).contDiffAt)
  have d0 : hsDet (0 : HSKernel Slot)=1 := by rw [cycle_exp _ (by simp)]; simp [cycle_sum_origin]
  have l0 : L 0=0 := by simp [L,a0,d0]
  have around : (fun e => Complex.log (ratio e)) =ᶠ[𝓝 0] fun e => c 0 e + L e := by
    have im := Complex.continuous_im.continuousAt.comp ((sc.1.continuous.continuousAt).add lc.continuousAt)
    have lim : Tendsto (fun e => (c 0 e+L e).im) (𝓝 0) (𝓝 0) := by simpa [c0,l0] using im.tendsto
    have nz := (hs_det_continuous.continuousAt.comp sa.1.continuous.continuousAt).eventually_ne
      (show hsDet (a 0 0)≠0 by rw [a0,d0]; exact one_ne_zero)
    filter_upwards [lim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),nz] with e he hn
    rw [show ratio e=Complex.exp (c 0 e)*hsDet (a 0 e) from exp_ratio hm hw h hh mx mom rev e]
    change hsDet (a 0 e) ≠ 0 at hn
    rw [show hsDet (a 0 e) = Complex.exp (L e) from (Complex.exp_log hn).symm,←Complex.exp_add]
    exact Complex.log_exp he.1 he.2.le
  rw [around.iteratedDeriv_eq p]
  change iteratedDeriv p (c 0 + L) 0 = _
  rw [iteratedDeriv_add (contDiff_infty.mp sc.1 p |>.contDiffAt) lc,sc.2,
    show iteratedDeriv p L 0=_ from log_hs_charge_jet _ p (contDiff_infty.mp sa.1 p |>.contDiffAt) a0]
  simp only [c,crossFunctional_apply,sa.2]
  rfl

include hm hw hh in
theorem physical_zero_charge_ratio
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) :
    chargeWeight m w 1 h mx mom 0/(wilsonZeroPhotonWeight m w h:ℂ)=1 := by
  have a0 : dressedMark hm hw h hh mx mom 0 0=0 := by simp [dressedMark]
  have d0 : hsDet (0 : HSKernel Slot)=1 := by rw [cycle_exp _ (by simp)]; simp [cycle_sum_origin]
  simpa [a0,d0] using exp_ratio hm hw h hh mx mom rev 0

end UV.WilsonCharge

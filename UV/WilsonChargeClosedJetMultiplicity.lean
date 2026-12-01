import UV.WilsonChargeConnectedSource

/-! Composition coefficients of the connected Wilson logarithm. A finite
polynomial with the prescribed charge derivatives is used to compare two
finite coefficient formulas. No analyticity in the electric charge is needed. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology

private def jetSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (a : ℕ→E) : FormalMultilinearSeries ℝ ℝ E :=
  fun j => if j≤p then ContinuousMultilinearMap.mkPiRing ℝ (Fin j) ((j.factorial:ℝ)⁻¹ • a j) else 0

private theorem charge_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ→E} {P : FormalMultilinearSeries ℝ ℝ E} (h : HasFPowerSeriesAt u P 0) (j : ℕ) :
    iteratedDeriv j u 0=j.factorial • P j (fun _ => 1) := by
  obtain ⟨r,hr⟩ := h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (hr.factorial_smul 1 j).symm

private theorem polynomial_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ) (a : ℕ→E) :
    let P := jetSeries p a
    HasFPowerSeriesAt P.sum P 0 ∧ ∀ j≤p,iteratedDeriv j P.sum 0=a j := by
  intro P
  have zero : ∀ᶠ j in atTop,P j=0 := (eventually_gt_atTop p).mono fun j hj => if_neg (not_le.mpr hj)
  have hp : 0<P.radius := by rw [P.radius_eq_top_of_eventually_eq_zero zero]; exact ENNReal.zero_lt_top
  have h := (P.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  refine ⟨h,fun j hj => ?_⟩
  rw [charge_coeff h,show P j=_ from if_pos hj,ContinuousMultilinearMap.mkPiRing_apply]
  have nz : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,nz]

/-- The labelled-partition and permutation count equals the ordered
composition coefficient. Each block of size j contributes the actual
jth charge derivative divided by j!, inside the original trace order. -/
theorem closed_partition_compositions {I : Type*} [DecidableEq I]
    (p : ℕ) (a : ℕ→HSKernel I) (a0 : a 0=0) :
    (∑ c : OrderedFinpartition p,∑ σ : Equiv.Perm (Fin c.length),
      cycleSeries I c.length (fun j => a (c.partSize (σ j))))=
    p.factorial • ∑ c : Composition p,cycleSeries I c.length (fun j =>
      ((c.blocksFun j).factorial:ℝ)⁻¹ • a (c.blocksFun j)) := by
  let P := jetSeries p a
  obtain ⟨hp,read⟩ := polynomial_jet p a
  have zero : P.sum 0=0 := (read 0 (Nat.zero_le p)).trans a0
  have L := log_hs_charge_jet P.sum p hp.analyticAt.contDiffAt zero
  have rr (c : OrderedFinpartition p) (i : Fin c.length) : iteratedDeriv (c.partSize i) P.sum 0=a (c.partSize i) :=
    read _ (c.partSize_le i)
  simp only [rr] at L
  rw [←L]
  have outer : HasFPowerSeriesAt (fun b : HSKernel I => Complex.log (hsDet b)) (cycleSeries I) (P.sum 0) := by
    rw [zero]; exact log_hs_series
  have eq := charge_coeff (outer.comp hp) p
  apply eq.trans
  apply congrArg (p.factorial • ·)
  simp only [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply,FormalMultilinearSeries.compAlongComposition_apply]
  apply sum_congr rfl
  intro c _
  apply congrArg (cycleSeries I c.length)
  funext j
  simp [FormalMultilinearSeries.applyComposition,jetSeries,c.blocksFun_le j,ContinuousMultilinearMap.mkPiRing_apply]

/-- Explicit multi-visit term for an arbitrary ordered word. The terms with
fewer than two visits vanish in the regularized determinant series. -/
def dividedTraceWord {I : Type*} (a : ℕ→HSKernel I) : (r : ℕ)→(Fin r→ℕ)→ℂ
  | 0,_ => 0
  | 1,_ => 0
  | n+2,s => ((-1:ℂ)^(n+1)/((n:ℂ)+2))*
      ((∏ j,((s j).factorial:ℂ))⁻¹*mixedVisitTrace I n (fun j => a (s j)))

theorem cycle_divided_trace {I : Type*} (a : ℕ→HSKernel I) (r : ℕ) (s : Fin r→ℕ) :
    cycleSeries I r (fun j => ((s j).factorial:ℝ)⁻¹ • a (s j))=dividedTraceWord a r s := by
  match r with
  | 0 | 1 => rfl
  | n+2 =>
    simp only [cycleSeries,dividedTraceWord,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
      ContinuousMultilinearMap.map_smul_univ]
    have fac : (∏ j,((s j).factorial:ℝ)⁻¹ : ℝ)=(∏ j,((s j).factorial:ℝ))⁻¹ := by simp
    rw [fac,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_prod]
    simp only [Complex.ofReal_natCast,pow_succ]
    ring

/-- At each specified ordered list of orders, the normalized trace is an
absolutely convergent sum over all internal Fourier-spin circulations
with that same cyclic and factorial coefficient on each path. -/
theorem divided_trace_word_paths {I : Type*} (a : ℕ→HSKernel I) (n : ℕ) (s : Fin (n+2)→ℕ) :
    let c := ((-1:ℂ)^(n+1)/((n:ℂ)+2))*(∏ j,((s j).factorial:ℂ))⁻¹
    let F := fun k : Fin (n+2)→I => c*mixedVisitPath (fun j => matrixEntry (a (s j))) k
    Summable (fun k => ‖F k‖) ∧ HasSum F (dividedTraceWord a (n+2) s) := by
  intro c F
  have ab := (mixed_visit_absolute (fun j => matrixEntry (a (s j))) (fun j => matrix_entry_square _)).1
  refine ⟨?_,?_⟩
  · simpa only [F,norm_mul] using ab.mul_left ‖c‖
  · rw [dividedTraceWord,mixed_visit_trace_paths,←mul_assoc]
    exact ab.of_norm.hasSum.mul_left c

/-- The degree-p Taylor coefficient of the regularized determinant
logarithm for a C^p real charge curve through the zero kernel. -/
theorem log_hs_divided_charge_coeff {I : Type*} [DecidableEq I] (f : ℝ→HSKernel I) (p : ℕ)
    (hf : ContDiffAt ℝ p f 0) (zero : f 0=0) :
    (p.factorial:ℂ)⁻¹*iteratedDeriv p (fun e => Complex.log (hsDet (f e))) 0=
      ∑ c : Composition p,dividedTraceWord (fun n => iteratedDeriv n f 0) c.length c.blocksFun := by
  rw [log_hs_charge_jet f p hf zero,closed_partition_compositions p (fun n => iteratedDeriv n f 0) (by simpa using zero)]
  have nz : (p.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  exact sum_congr rfl (fun c _ => cycle_divided_trace (fun n => iteratedDeriv n f 0) c.length c.blocksFun)

/-- The Taylor coefficient of the physical logarithmic ratio contains the
displaced one-visit trace, its crossed free-trace subtraction and the
ordered cycles with their exact charge and cyclic normalization. -/
theorem physical_connected_composition_coefficient {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4→ℝ) (hh : ∀ j,1≤h j) {X : Fin 4→Bool→Torus→ℝ}
    (mx : ∀ j o,Measurable (X j o))
    (mom : ∀ j o (j' : ℕ),MemLp (fun x => |X j o x|^j') 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (p : ℕ) :
    let a := dressedMark hm hw h hh mx mom
    let A := chargeKernelMark m w 1 h mx mom
    let tr := chargeTraceMark m w 1 h X
    (p.factorial:ℂ)⁻¹*iteratedDeriv p (fun e => Complex.log
      (chargeWeight m w 1 h mx mom e/(wilsonZeroPhotonWeight m w h:ℂ))) 0=
      (p.factorial:ℂ)⁻¹*(tr p 0-(if p=0 then tr 0 0 else 0)-
          crossedTrace (matrixEntry (A 0 0)) (matrixEntry (a p 0)))+
        ∑ c : Composition p,dividedTraceWord (fun j => a j 0) c.length c.blocksFun := by
  intro a A tr
  have az : a 0 0=0 := by simp [a,dressedMark]
  rw [physical_connected_electric_orders hm hw h hh mx mom rev,connectedElectricJet]
  change (p.factorial:ℂ)⁻¹*(_+∑ c : OrderedFinpartition p,∑ σ : Equiv.Perm (Fin c.length),
      cycleSeries FourierSpinSlot c.length (fun j => a (c.partSize (σ j)) 0))=_
  rw [mul_add,closed_partition_compositions p (fun j => a j 0) az,nsmul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ (show (p.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero p),one_mul]
  apply congrArg₂ (·+·) rfl
  exact sum_congr rfl (fun c _ => cycle_divided_trace (fun j => a j 0) c.length c.blocksFun)

end UV.WilsonCharge

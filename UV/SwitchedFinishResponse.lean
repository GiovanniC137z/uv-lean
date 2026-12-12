import UV.SwitchedFinishIntegrable

/-! Differentiation under the complete two-hop integral, in arbitrary
probe directions. Insertions retain both orientations of every link. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ} {ℓ:ℤ} {j:ℕ}

def switchLinear (hT:0<T) (d:ℝ) (q:ReturnHistory T) : SlabProbe T →L[ℝ] ℝ :=
  probeChordFunctional (2*π/d) (projIcc 0 T hT.le q.1.1.1) (firstR q) q.2.2.1 (firstLift q) +
  probeChordFunctional (2*π/d) (projIcc 0 T hT.le q.1.1.2) (lastR q)
    (q.2.2.1+firstLift q) (lastLift d q)

theorem switch_mark_prod (hT:0<T) (d:ℝ) (B:Fin j→SlabProbe T) (q:ReturnHistory T) :
    switchMark hT d B q = ∏ i,switchLinear hT d q (B i) := rfl

theorem switch_linear_meas (hT:0<T) (d:ℝ) (A:SlabProbe T) :
    Measurable (fun q=>switchLinear hT d q A) := by
  simpa only [show switchMark hT d (fun _:Fin 1=>A)=(fun q=>switchLinear hT d q A) by
    funext q;rw [switch_mark_prod];simp] using switch_mark_meas hT d (fun _:Fin 1=>A)

theorem switch_mark_cons (hT:0<T) (d:ℝ) (B:Fin j→SlabProbe T) (A:SlabProbe T)
    (q:ReturnHistory T) :
    switchMark hT d (Fin.cons A B) q = switchLinear hT d q A * switchMark hT d B q := by
  rw [switch_mark_prod,Fin.prod_univ_succ,switch_mark_prod]
  simp

def switchEntry (hT:0<T) (d:ℝ) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T)
    (e:ℝ) (A:SlabProbe T) (q:ReturnHistory T) : ℂ :=
  ↑(switchKill ℓ q * returnCost d q ^ n * switchMark hT d B q) *
    (exp (-(e^2*returnCost d q)):ℂ) * Complex.exp (↑(e*switchLinear hT d q A)*Complex.I)

def switchResponse (hT:0<T) (d κ m:ℝ) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T)
    (e:ℝ) (A:SlabProbe T) : ℂ :=
  ∫ q,switchEntry hT d ℓ n B e A q ∂returnLaw hT d κ m

theorem switched_entry_meas (hT:0<T) (hd:0<d) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T)
    (e:ℝ) (A:SlabProbe T) : Measurable (switchEntry hT d ℓ n B e A) := by
  have k := switch_kill_meas (T:=T) ℓ
  have b := switch_mark_meas hT d B
  have c := (return_cost_data (T:=T) hd).1
  have l := switch_linear_meas hT d A
  unfold switchEntry;fun_prop

theorem switch_entry_norm (hT:0<T) (hd:0<d) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T)
    (e:ℝ) (A:SlabProbe T) (q:ReturnHistory T) :
    ‖switchEntry hT d ℓ n B e A q‖ ≤
      ‖switchKill ℓ q * returnCost d q ^ n * switchMark hT d B q‖ := by
  rw [switchEntry,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (sq_nonneg _) ((return_cost_data hd).2 _))))

theorem switch_entry_integrable (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m) (hl:ℓ≠0)
    (n:ℕ) (B:Fin j→SlabProbe T) (e:ℝ) (A:SlabProbe T) :
    Integrable (switchEntry hT d ℓ n B e A) (returnLaw hT d κ m) :=
  (switched_moments hT hd hk hm hl n B).norm.mono'
    (switched_entry_meas hT hd ℓ n B e A).aestronglyMeasurable
    (.of_forall (switch_entry_norm hT hd ℓ n B e A))

set_option maxHeartbeats 1000000 in
theorem switch_response_probe (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m) (hl:ℓ≠0)
    (n:ℕ) (B:Fin j→SlabProbe T) (e:ℝ) (A P:SlabProbe T) :
    HasDerivAt (fun x:ℝ=>switchResponse hT d κ m ℓ n B e (A+x • P))
      (Complex.I*e*switchResponse hT d κ m ℓ n (Fin.cons P B) e A) 0 := by
  let μ := returnLaw hT d κ m
  let F (x:ℝ) := switchEntry hT d ℓ n B e (A+x • P)
  let J := Fin.cons (α:=fun _=>SlabProbe T) P B
  let G (x:ℝ) (q:ReturnHistory T) := Complex.I*e*switchEntry hT d ℓ n J e (A+x • P) q
  let U (q:ReturnHistory T) := ‖Complex.I*e‖*‖switchKill ℓ q * returnCost d q^n * switchMark hT d J q‖
  have i : Integrable U μ := (switched_moments hT hd hk hm hl n J).norm.const_mul _
  have bounds : ∀ᵐ q ∂μ,∀ x∈Metric.ball (0:ℝ) 1,‖G x q‖≤U q := by
    apply ae_of_all
    intro q x _
    unfold G; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (switch_entry_norm hT hd ℓ n J e _ q) (norm_nonneg _)
  have dg : ∀ᵐ q ∂μ,∀ x∈Metric.ball (0:ℝ) 1,HasDerivAt (fun x=>F x q) (G x q) x := by
    apply ae_of_all
    intro q x _
    have dh : HasDerivAt (fun t:ℝ=>switchLinear hT d q (A+t • P)) (switchLinear hT d q P) x := by
      simpa only [map_add,map_smul,smul_eq_mul,one_mul] using
        (((hasDerivAt_id' x).mul_const (switchLinear hT d q P)).const_add (switchLinear hT d q A))
    unfold F G J switchEntry
    rw [switch_mark_cons]
    convert (((dh.const_mul e).ofReal_comp.mul_const Complex.I).cexp.const_mul _) using 1
    push_cast;ring
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (bound:=U) (by norm_num : (0:ℝ)<1) (.of_forall fun _=>
      (switched_entry_meas hT hd ℓ n B e _).aestronglyMeasurable)
    (switch_entry_integrable hT hd hk hm hl n B e _) ((switched_entry_meas hT hd ℓ n J e (A+(0:ℝ) • P)).const_mul (Complex.I*e)).aestronglyMeasurable bounds i dg).2
  unfold G at main
  have eq : A+(0:ℝ) • P=A := by ext; simp
  simp only [eq,integral_const_mul] at main
  exact main

end UV.ClosedReturn

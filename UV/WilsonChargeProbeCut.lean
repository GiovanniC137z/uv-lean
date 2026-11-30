import UV.WilsonChargeProbeBlock

/-! The finite bordered determinant uses the original two charged
probe slots and the reciprocal principal symbol on the incoming slot. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Matrix Finset Set UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal ComplexConjugate ComplexInnerProductSpace
variable {J : Type*} [Fintype J] [DecidableEq J]
private abbrev Slot := FourierSpinSlot

def probeBox (J : Type*) [Fintype J] (s : Finset TorusMode) : Finset (Slot⊕J) := (spinBox s).disjSum univ

omit [DecidableEq J] in
theorem probe_exhaust : Tendsto (probeBox J) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [tendsto_atTop.mp spin_exhaust a.toLeft] with s hs
  exact subset_disjSum.mpr ⟨hs,subset_univ _⟩

def probeBoxEquiv (s : Finset TorusMode) : ((Fin 4×s)⊕J) ≃ probeBox J s where
  toFun
    | .inl a => ⟨.inl ((spinBoxEquiv s) a).val,inl_mem_disjSum.mpr ((spinBoxEquiv s) a).2⟩
    | .inr b => ⟨.inr b,inr_mem_disjSum.mpr (mem_univ _)⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ((spinBoxEquiv s).symm ⟨a,inl_mem_disjSum.mp h⟩)
    | ⟨.inr b,_⟩ => .inr b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a|b,h⟩ <;> rfl

private def slotOf {s : Finset TorusMode} (i : Fin 4×s) : Slot := (i.1,i.2.val)
def probeRows (s : Finset TorusMode) (u : J→ChargedSpace) : Matrix J (Fin 4×s) ℂ := fun i a => conj (u i (slotOf a))
def probeCols (s : Finset TorusMode) (v : J→ChargedSpace) : Matrix (Fin 4×s) J ℂ := fun a i => v i (slotOf a)

private theorem read_coord (s : Finset TorusMode) (x : ChargedSpace) (a : spinBox s) :
    schurRead (modeBasis Slot) (spinBox s) x a=x a.val := by
  change inner ℂ (modeBasis Slot a.val) x=_
  rw [←(modeBasis Slot).repr_apply_apply]
  rfl

private theorem dual_coord (x : ChargedSpace) (i : Slot) : inner ℂ x (modeBasis Slot i)=conj (x i) := by
  rw [←inner_conj_symm,←(modeBasis Slot).repr_apply_apply]
  rfl

omit [Fintype J] [DecidableEq J] in
private theorem probed_entry {m w : ℝ} (hm : 0<m) (hw : 0≤w) (g : ℝ) (h : Fin 4→ℝ)
    (F : Fin 4→Bool→Torus→ℂ) (s : Finset TorusMode) (u v : J→ChargedSpace) (i j : J) :
    ((probeRows s u*(measuredMatrix s m w g h F)⁻¹)*probeCols s (fun j => principalDivision hm hw (v j))) i j =
      cutOpenPair s m w g h F (u i) (v j) := by
  let e := spinBoxEquiv s
  let B := (measuredMatrix s m w g h F)⁻¹*principalWeight s m w
  have col : probeCols s (fun j => principalDivision hm hw (v j)) = principalWeight s m w*probeCols s v := by
    ext1 a b
    rw [principalWeight,diagonal_mul]
    rfl
  rw [col,Matrix.mul_assoc,←Matrix.mul_assoc _ (principalWeight s m w) _,Matrix.mul_apply]
  change (∑ a : Fin 4×s,probeRows s u i a*(B*probeCols s v) a j)=_
  simp only [cutOpenPair,schurWrite,inner_sum,inner_smul_right,dual_coord]
  rw [←e.sum_comp]
  apply sum_congr rfl
  intro a _
  rw [mul_comm]
  apply congrArg (fun z : ℂ => z*conj (u i (slotOf a)))
  change (∑ k : Fin 4×s, B a k * v j (slotOf k)) =
    ∑ k : spinBox s,B (e.symm (e a)) (e.symm k)*schurRead (modeBasis Slot) (spinBox s) (v j) k
  rw [←e.sum_comp]
  simp only [Equiv.symm_apply_apply,read_coord]
  rfl

private theorem det_reindex {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (A : Matrix L L ℂ) (e : K≃L) : regularizedDet A=regularizedDet (A.submatrix e e) := by
  have add : (1+A).submatrix e e=1+A.submatrix e e := by simp [submatrix_add,submatrix_one_equiv]
  have tr : (A.submatrix e e).trace=A.trace := e.sum_comp (fun i => A i i)
  rw [regularizedDet,regularizedDet,tr,←add,det_submatrix_equiv_self]

def borderedSource {m w : ℝ} (hm : 0<m) (hw : 0≤w) (u v : J→ChargedSpace) (a : TraceKernel Slot) :
    TraceKernel (Slot⊕J) := (a.1-(Fintype.card J:ℂ),padKernel Slot J a.2+probeBorder u (fun j => principalDivision hm hw (v j)))

/-- At every measured cutoff the added source slots give exactly the
charged probe determinant times the restored vacuum. -/
theorem bordered_cut_weight {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (u v : J→ChargedSpace)
    (F : Fin 4→Bool→Torus→ℂ) (a : TraceKernel Slot)
    (tr : a.1=(g:ℂ)*wilsonFirstWeight m w h F) (ent : matrixEntry a.2=chargedKernel m w g h F)
    (s : Finset TorusMode) (unit : IsUnit (measuredMatrix s m w g h F)) :
    restoredCut (probeBox J s) (borderedSource hm hw u v a) =
      sampleWeight s m w g h F*cutMinor s m w g h F u v := by
  let B := (g:ℂ) • sampleSection (fun k : s => k.val) m w h F
  let U := probeRows s u
  let V := probeCols s (fun j => principalDivision hm hw (v j))
  let r := borderedSource hm hw u v a
  have block : (hsSection (probeBox J s) r.2).submatrix (probeBoxEquiv s) (probeBoxEquiv s) =
      fromBlocks B V (-U) (-1) := by
    ext1 i j
    change matrixEntry (padKernel Slot J a.2+probeBorder u _) ((probeBoxEquiv s i).val) ((probeBoxEquiv s j).val)=_
    rw [bordered_entry,ent]
    rcases i with i|i <;> rcases j with j|j <;> rfl
  have minor : ((U*(1+B)⁻¹)*V).det=cutMinor s m w g h F u v :=
    congrArg Matrix.det (funext fun i => funext fun j => probed_entry hm hw g h F s u v i j)
  change Complex.exp (a.1-_) * regularizedDet (hsSection (probeBox J s) r.2)=_
  rw [det_reindex _ (probeBoxEquiv s),block,bordered_det B U V unit,tr,minor]
  rfl

end UV.WilsonCharge

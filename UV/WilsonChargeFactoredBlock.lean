import UV.WilsonChargeFredholm

/-! Exact physical zero-photon division on each spinor momentum. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Matrix.Norms.L2Operator

def referenceHop (m w : ℝ) (h : Fin 4→ℝ) (k : TorusMode) : DiracMatrix :=
  (wilsonPrincipal m w k:ℂ)⁻¹ • wilsonFreeHop w k h

def freeMultiplier (m w : ℝ) (h : Fin 4→ℝ) (k : TorusMode) : DiracMatrix := (1+referenceHop m w h k)⁻¹

theorem free_block_unit {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (k : TorusMode) :
    IsUnit (1+referenceHop m w h k) := by
  apply (isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro he
  have pos := wilson_free_relative_det_pos hm hw k h
  change 0<(1+referenceHop m w h k).det.re at pos
  rw [he,Complex.zero_re] at pos
  exact (lt_irrefl _) pos

theorem free_multiplier_physical {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (k : TorusMode) :
    freeMultiplier m w h k = (wilsonPrincipal m w k:ℂ) •
      freeDiracPropagator (wilsonCosineMass m w k h) (wilsonSineMomentum k h) := by
  let p := (wilsonPrincipal m w k:ℂ)
  have hp : p≠0 := Complex.ofReal_ne_zero.mpr (show 0<wilsonPrincipal m w k by dsimp [wilsonPrincipal]; positivity).ne'
  let D := p • (1:DiracMatrix)+wilsonFreeHop w k h
  have eq : D = p • (1+referenceHop m w h k) := by
    dsimp [D,referenceHop]; rw [smul_add,smul_smul,show p*(wilsonPrincipal m w k:ℂ)⁻¹=1 from mul_inv_cancel₀ hp,one_smul]
  have un := (isUnit_iff_isUnit_det _).mp (free_block_unit hm hw h k)
  have id : (1+referenceHop m w h k)*freeMultiplier m w h k=1 := mul_nonsing_inv _ un
  have rr : D*(p⁻¹ • freeMultiplier m w h k)=1 := by
    rw [eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hp,one_smul,id]
  have inv : D⁻¹=p⁻¹ • freeMultiplier m w h k := inv_eq_right_inv rr
  rw [←wilson_free_exact_inverse hm hw]
  change _ = p • D⁻¹
  rw [inv,smul_smul,mul_inv_cancel₀ hp,one_smul]

theorem sample_free_section {ι : Type*} [DecidableEq ι] (mode : ι→TorusMode) (inj : Function.Injective mode)
    (m w : ℝ) (h : Fin 4→ℝ) :
    sampleSection mode m w h (fun _ _ _ => 1) = blockDiagonal (fun k => referenceHop m w h (mode k)) := by
  let X := fun (_ : Fin 4) (_ : Bool) (_ : Torus) => (0:ℝ)
  have hm (j b) : Measurable (X j b) := measurable_const
  have moments (j b) (n : ℕ) : MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume := memLp_const (|(0:ℝ)|^n)
  have on : (fun j b x => phaseMark 0 0 (X j b x)) = fun _ _ _ => 1 := by funext j b x; simp [phaseMark]
  rw [←on,sample_section_mark mode m w h hm moments 0]
  exact section_zero mode m w h hm moments inj

def applySpin (B : TorusMode→DiracMatrix) (G : FourierSpinSlot→FourierSpinSlot→ℂ)
    (i j : FourierSpinSlot) : ℂ :=
  ∑ u,B i.2 i.1 u*G (u,i.2) j

theorem spin_left_section (B : TorusMode→DiracMatrix) (G : FourierSpinSlot→FourierSpinSlot→ℂ)
    (s : Finset TorusMode) :
    spinCut (applySpin B G) s = blockDiagonal (fun k : s => B k.val)*spinCut G s := by
  ext1 i j
  simp only [spinCut,applySpin,mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

def differenceKernel (m w : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (i j : FourierSpinSlot) := sampleSection id m w h F i j-sampleSection id m w h (fun _ _ _ => 1) i j

def dressedKernel (m w : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ) :=
  applySpin (freeMultiplier m w h) (differenceKernel m w h F)

/-- Each dressed insertion uses the physical free propagator on the
outgoing momentum and the unpreconditioned difference of the two hops. -/
theorem dressed_kernel_entry {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (F : Fin 4→Bool→Torus→ℂ) (i j : FourierSpinSlot) :
    dressedKernel m w h F i j = ∑ u,
      freeDiracPropagator (wilsonCosineMass m w i.2 h) (wilsonSineMomentum i.2 h) i.1 u *
        ((wilsonPrincipal m w i.2:ℂ)*differenceKernel m w h F (u,i.2) j) := by
  simp only [dressedKernel,applySpin,free_multiplier_physical hm hw,Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun u _ => by ring

theorem free_section_right_inverse {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (s : Finset TorusMode) :
    let A₀ := sampleSection (fun k : s => k.val) m w h (fun _ _ _ => 1)
    (1+A₀)*blockDiagonal (fun k : s => freeMultiplier m w h k)=1 := by
  intro A₀
  let B := fun k : s => referenceHop m w h (k:TorusMode)
  have eq : A₀=blockDiagonal B := sample_free_section _ Subtype.val_injective m w h
  have d : 1+A₀=blockDiagonal (fun k => 1+B k) := by rw [eq,←blockDiagonal_one,←blockDiagonal_add]; rfl
  let R := blockDiagonal (fun k : s => freeMultiplier m w h k)
  change (1+A₀)*R=1
  rw [d]
  change blockDiagonal _ * blockDiagonal _=1
  rw [←blockDiagonal_mul,←blockDiagonal_one]
  congr 1
  funext k
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (free_block_unit hm hw h k.val))

theorem dressed_section {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (s : Finset TorusMode) :
    let A := sampleSection (fun k : s => k.val) m w h F
    let A₀ := sampleSection (fun k : s => k.val) m w h (fun _ _ _ => 1)
    let Y := spinCut (dressedKernel m w h F) s
    Y=(1+A₀)⁻¹*(A-A₀) ∧ A=A₀+Y+A₀*Y := by
  intro A A₀ Y
  let R := blockDiagonal (fun k : s => freeMultiplier m w h k)
  have id : (1+A₀)*R=1 := free_section_right_inverse hm hw h s
  have yy : Y=R*(A-A₀) := spin_left_section _ _ s
  refine ⟨yy.trans (congrArg (·*(A-A₀)) (inv_eq_right_inv id).symm),?_⟩
  have q : (1+A₀)*Y = A-A₀ := by rw [yy,←mul_assoc,id,one_mul]
  rw [add_mul,one_mul] at q
  calc A = A₀+(A-A₀) := by abel
       _ = _ := by rw [←q,add_assoc]

end UV.WilsonCharge

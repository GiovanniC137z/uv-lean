import UV.HeatLinkSourceIncidence
import UV.HeatLinkSourceGraphs

/-! Elimination of the momentum labels of the original charged matrix
entries and Wick covariances. Restricting a finite cutoff selects a subset
of this same sum; no multiplicity is lost at a coincident Fourier momentum. -/
noncomputable section
open Classical MeasureTheory Finset UV.SectorPlane UV.WilsonCharge
open scoped ENNReal Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

@[ext] structure WordModes (G : Shape) (b : NormalReciprocalBasis) where
  ends : Fin G.photons×Bool→NormalReciprocalLattice b
  loops : LoopLabels G b
  paths : ChainLabels G b

def rawPort (y : WordModes G b) : End G x→NormalReciprocalLattice b := Sum.elim y.ends D.probe

def transfer (y : WordModes G b) (v : Visit G) := ∑ j,D.rawPort y (D.labels ⟨v,j⟩)

/-- The row minus column rule for every Fourier matrix element and the
opposite-momentum rule for every Gaussian contraction, before elimination. -/
def allowed (y : WordModes G b) : Prop :=
  (∀ i, y.ends (i,false)= -y.ends (i,true)) ∧
  (∀ i,cycleTransfers (fun j => D.transfer y (.inl ⟨i,j⟩)) (y.loops i)) ∧
  (∀ i,y.paths i 0=D.source i ∧ y.paths i (Fin.last _)=D.sink i ∧
    chainTransfers (fun j => D.transfer y (.inr ⟨i,j⟩)) (y.paths i))

def freeModes (y : WordModes G b) : G.Modes b := (fun i => y.ends (i,true),fun i => y.loops i 0)

def liftModes (z : G.Modes b) : WordModes G b where
  ends t := if t.2 then z.1 t.1 else -z.1 t.1
  loops i j := z.2 i+D.closedShift z.1 i j
  paths i := routedChain (fun j => D.step (.inr ⟨i,j⟩) z.1) (D.source i)

private theorem port_read (y : WordModes G b) (h : ∀ i,y.ends (i,false)= -y.ends (i,true)) :
    D.rawPort y=D.momentum (freeModes y).1 := by
  funext e
  rcases e with ⟨i,s⟩|j
  · cases s
    · exact h i
    · rfl
  · rfl

private theorem allowed_read (y : WordModes G b) :
    D.allowed y ↔ (∀ i,y.ends (i,false)= -y.ends (i,true)) ∧ D.carries (freeModes y).1 y.loops y.paths := by
  unfold allowed
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,by simpa only [transfer,D.port_read y a,step,carries] using h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by simpa only [transfer,D.port_read y a,step,carries] using h⟩

theorem free_lift (z : G.Modes b) : freeModes (D.liftModes z)=z := by
  ext i <;> simp [freeModes,liftModes,closedShift]

def selected_modes :
    {z : G.Modes b // D.conserved z.1} ≃ {y : WordModes G b // D.allowed y} := by
  refine ⟨fun z => ⟨D.liftModes z.val,?_⟩,fun y => ⟨freeModes y.val,?_⟩,?_,?_⟩
  · rw [D.allowed_read,D.free_lift,D.solve_transfers]
    refine ⟨fun _ => rfl,z.2,fun i j => ?_,fun _ _ => rfl⟩
    simp [liftModes,closedShift]
  · exact ((D.solve_transfers ..).mp ((D.allowed_read _).mp y.2).2).1
  · exact fun z => Subtype.ext (D.free_lift z.val)
  · intro y
    have hy := (D.allowed_read _).mp y.2
    obtain ⟨_,kl,ol⟩ := (D.solve_transfers ..).mp hy.2
    apply Subtype.ext
    have ends : (D.liftModes (freeModes y.val)).ends=y.val.ends := by
      funext ⟨i,f⟩
      cases f
      · exact (hy.1 i).symm
      · rfl
    exact WordModes.ext ends (funext fun i => funext fun j => (kl i j).symm)
      (funext fun i => funext fun j => (ol i j).symm)

/-- The position-space spin vertex for arbitrary row, column and photon momenta. -/
def matrixVisit (y : WordModes G b) (v : Visit G) (k l : NormalReciprocalLattice b) (m σ : ℝ) :=
  propagator m σ k * ∫ z,(phase l z*∏ j,chordLeg (D.direction (D.labels ⟨v,j⟩))
    (D.rawPort y (D.labels ⟨v,j⟩)) 0 z) • spinKernel σ z

def wordCoefficient (m σ r : ℝ) (y : WordModes G b) : ℂ := by
  classical
  let W := fun i => (D.matrixVisit y (.inl ⟨i,0⟩) (y.loops i 0) (y.loops i (0+1)) m σ *
    normalOrderedWord (fun j : Fin (G.cycleLength i) => D.matrixVisit y (.inl ⟨i,j.succ⟩) (y.loops i j.succ)
        (y.loops i (j.succ+1)) m σ)).trace
  let O := fun i => (normalOrderedWord (fun j : Fin (G.openLength i) => D.matrixVisit y (.inr ⟨i,j⟩)
      (y.paths i j.castSucc) (y.paths i j.succ) m σ)*propagator m σ (y.paths i (Fin.last _))) (D.row i) (D.column i)
  let edge := fun i => ((wilsonTransverseEntry (D.direction (.inl (i,true))) (D.direction (.inl (i,false))) (y.ends (i,true)) *
    photon r (y.ends (i,true)):ℝ):ℂ)
  exact if D.allowed y then (D.externalFactor r:ℂ)*((∏ i,edge i)*(∏ i,O i))*(∏ i,W i) else 0

private theorem read_visit (y : WordModes G b) (v : Visit G) (k l : NormalReciprocalLattice b) {m σ : ℝ}
    (he : ∀ i,y.ends (i,false)= -y.ends (i,true)) (h : k-l=D.step v (freeModes y).1) :
    D.matrixVisit y v k l m σ=D.sourceVertex v (freeModes y).1 k m σ := by
  have hl : (l:OSFourSpace)=(k:OSFourSpace)-∑ j,(D.momentum (freeModes y).1 (D.labels ⟨v,j⟩):OSFourSpace) := by
    have eq : l=k-D.step v (freeModes y).1 := by rw [←h]; abel
    simpa only [step,Submodule.coe_sub,Submodule.coe_sum] using congrArg (fun a : NormalReciprocalLattice b => (a:OSFourSpace)) eq
  simp only [matrixVisit,sourceVertex,D.port_read y he,hl]

theorem word_read (m σ r : ℝ) (y : WordModes G b) (hy : D.allowed y) :
    D.wordCoefficient m σ r y=D.bareAmplitude m σ r (freeModes y) := by
  obtain ⟨ep,cy,op⟩ := (D.allowed_read y).mp hy
  obtain ⟨bal,kl,ol⟩ := (D.solve_transfers ..).mp ⟨cy,op⟩
  let z := freeModes y
  have cl (i) (j) := D.read_visit (m:=m) (σ:=σ) y (.inl ⟨i,j⟩) _ _ ep (cy i j)
  have oc (i) (j) := D.read_visit (m:=m) (σ:=σ) y (.inr ⟨i,j⟩) _ _ ep ((op i).2.2 j)
  have out (i) (j : Fin (G.openLength i)) : (y.paths i j.castSucc:OSFourSpace)=
      (D.source i:OSFourSpace)+(D.openShift z.1 i j:OSFourSpace) := by
    rw [ol]; simp [routedChain,openShift,z,sub_eq_add_neg]
  have loop (i) (j : Fin (G.cycleLength i)) : (y.loops i j.succ:OSFourSpace)=
      (z.2 i:OSFourSpace)+(D.closedShift z.1 i j.succ:OSFourSpace) := by rw [kl i j.succ]; rfl
  simp only [wordCoefficient,bareAmplitude,if_pos hy,if_pos bal,cl,oc,out,loop,fun i => (op i).2.1]
  rfl

/-- Equality of positive sums, including before their finiteness is known. -/
theorem eliminate (m σ r : ℝ) :
    (∑' y,ENNReal.ofReal ‖D.wordCoefficient m σ r y‖)=∑' z,ENNReal.ofReal ‖D.bareAmplitude m σ r z‖ := by
  classical
  let F := fun y => ENNReal.ofReal ‖D.wordCoefficient m σ r y‖
  let H := fun z => ENNReal.ofReal ‖D.bareAmplitude m σ r z‖
  have lift (z : {z : G.Modes b // D.conserved z.1}) :
      F ((D.selected_modes z).val)=H z.val := by
    rw [show F ((D.selected_modes z).val)=H (freeModes ((D.selected_modes z).val)) from
      congrArg (fun a : ℂ => ENNReal.ofReal ‖a‖) (D.word_read m σ r _ (D.selected_modes z).property)]
    exact congrArg H (D.free_lift _)
  have restrictL := tsum_subtype_eq_of_support_subset (f:=F) (s:={y | D.allowed y}) (by
    intro y hy
    by_contra hn
    change ¬D.allowed y at hn
    exact hy (by simp [F,wordCoefficient,hn]))
  have restrictR := tsum_subtype_eq_of_support_subset (f:=H) (s:={z | D.conserved z.1}) (by
    intro z hz
    by_contra hn
    change ¬D.conserved z.1 at hn
    exact hz (by simp [H,bareAmplitude,hn]))
  exact restrictL.symm.trans (((D.selected_modes.tsum_eq (fun y => F y.val)).symm.trans (tsum_congr lift)).trans restrictR)

end UV.HeatLinkMarks.ChordGraph

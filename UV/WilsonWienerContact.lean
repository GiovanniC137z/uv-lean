import UV.WilsonWienerAveragedTrace
import UV.WilsonWienerPhotonEdges

/-! The physical spin trace for a single closed Wilson hop bearing finitely
many external marks and sewn photon pairs. The charged inverse is the full
zero-field inverse at unit visit coefficient. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal ComplexOrder
attribute [local instance] Real.fact_zero_lt_one
local instance contactCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance contactCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def contactCell {a : ℕ} (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool)
    (P : Fin a → Frequency) (k : Frequency) (x : LengthTorus) : DiracMatrix :=
  let h := cellLength x
  let l := (wilsonHopSign s:ℝ)*h j
  let S := ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹
  let spin := wilsonVisitSpin j (wilsonHopSign s) (h j) w
  (preparedVacuum m w ρ x:ℂ) • (S*(((-Complex.I)^a*∏ i,wilsonSegmentMark (P i j) l) • spin))

def contactAmplitude {a : ℕ} (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool)
    (P : Fin a → Frequency) (k : Frequency) : ℂ :=
  ∫ x : LengthTorus, wilsonMarkCharacter (wilsonHopSign s*k j) (cellLength x j) *
    (contactCell m w ρ j s P k x).trace

/-- A charged sum over all four components retaining each mark's axial
factor. No transfer-dependent constant is introduced. -/
theorem contact_matrix_budget {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (a : ℕ) : ∃ K : ℝ≥0∞, K<⊤ ∧ ∀ j s (P : Fin a → Frequency),
      (∀ k, Continuous (contactCell m w ρ j s P k)) ∧
      (∑' k, ENNReal.ofReal ‖mFourierCoeff (contactCell m w ρ j s P k) (Pi.single j (-(wilsonHopSign s*k j)))‖) ≤
        K*ENNReal.ofReal (∏ i,markScale (P i j)) := by
  classical
  obtain ⟨R,C,_,_,hC,free⟩ := all_mode_wiener hm hw
  obtain ⟨U,L,D,E,ru,rl,hD,hE,vertex⟩ := marked_vertex_budget w
  obtain ⟨B,vac⟩ := prepared_vacuum_symbol hm hw ρ sm supp
  let A := ENNReal.ofReal C * ENNReal.ofReal (∑' k, ((wilsonPrincipal m w k)⁻¹)^2) +
    ENNReal.ofReal (m+4*w)⁻¹*106
  let S := fun (k : Frequency) (x : LengthTorus) =>
    ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹
  have hB : 0≤B := (norm_nonneg _).trans (vac.bound 0)
  refine ⟨A*ENNReal.ofReal (B*(D*E^a)),by dsimp [A]; finiteness,?_⟩
  intro j s P
  let v := markedVertex U L w j s 0 P
  let V := fun x => realSpin (preparedVacuum m w ρ x)*v x
  let N := ∏ i,markScale (P i j)
  have hv := vac.product (vertex j s 0 P)
  have matchTerm (k x) : S k x*V x=contactCell m w ρ j s P k x := by
    let h := cellLength x
    have lift := (cell_read x).2
    by_cases box : ∀ i,h i∈Icc (1:ℝ) 2
    · have us : S k x=((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹ :=
        (congrArg (S k) lift).symm.trans ((free k).1 h box)
      have vs := marked_vertex_on_box ru rl w j s (0:Frequency) P h (box j)
      change v (lengthPoint h)=_ at vs
      rw [lift] at vs
      simp only [Pi.zero_apply,mul_zero,wilsonMarkCharacter,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one] at vs
      dsimp only [V]
      rw [vs,us]
      simp only [contactCell,h,realSpin,smul_mul_assoc,one_mul,mul_smul_comm]
      exact smul_comm _ _ _
    · obtain ⟨i,out⟩ := not_forall.mp box
      have z : ρ i (cellLength x i)=0 := Function.notMem_support.mp (fun nz => out (supp i nz))
      have zero : preparedVacuum m w ρ x=0 := by
        unfold preparedVacuum
        exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) z) _
      simp only [V,contactCell,zero,realSpin,Complex.ofReal_zero,zero_smul,zero_mul,mul_zero]
  let F := fun k x => S k x*V x
  have cf (k) : Continuous (F k) := (((free k).2.1).product hv).continuous
  have bd := averaged_line_budget (S:=S) hm hw hC.le hv j (!s) (fun k => (free k).2.2)
  have eq (k : Frequency) : (if !s then k j else -(k j)) = -(wilsonHopSign s*k j) := by
    cases s <;> simp [wilsonHopSign]
  change (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (F k)
    (Pi.single j (if !s then k j else -(k j)))‖) ≤ A*ENNReal.ofReal (B*(D*E^a*N)) at bd
  simp_rw [eq] at bd
  have same (k) : contactCell m w ρ j s P k=F k := (funext (matchTerm k)).symm
  simp_rw [same]
  refine ⟨cf,bd.trans_eq ?_⟩
  rw [←mul_assoc B,ENNReal.ofReal_mul (mul_nonneg hB (mul_nonneg hD (pow_nonneg hE.le a)))]
  dsimp only [N]; ac_rfl

theorem contact_budget {m w : ℝ} (hm : 0<m) (hw : 0≤w) (ρ : Fin 4 → ℝ → ℝ)
    (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j)) (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (a : ℕ) : ∃ K : ℝ≥0∞, K<⊤ ∧ ∀ j s (P : Fin a → Frequency),
      (∑' k, ENNReal.ofReal ‖contactAmplitude m w ρ j s P k‖) ≤
        K*ENNReal.ofReal (∏ i,markScale (P i j)) := by
  obtain ⟨K,finite,budget⟩ := contact_matrix_budget hm hw ρ sm supp a
  refine ⟨4*K,ENNReal.mul_lt_top (by norm_num) finite,?_⟩
  intro j s P
  let F := contactCell m w ρ j s P
  let q := fun k : Frequency => (Pi.single j (-(wilsonHopSign s*k j)) : Frequency)
  obtain ⟨regular,bd⟩ := budget j s P
  have read (k) : contactAmplitude m w ρ j s P k = (mFourierCoeff (F k) (q k)).trace :=
    shifted_trace_integral _ (regular k) _ _
  calc
    _ ≤ ∑' k, (4:ℝ≥0∞)*ENNReal.ofReal ‖mFourierCoeff (F k) (q k)‖ := by
      apply ENNReal.tsum_le_tsum; intro k
      rw [read]
      simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (wilson_trace_le_opnorm (mFourierCoeff (F k) (q k)))
    _ ≤ _ := by rw [ENNReal.tsum_mul_left,mul_assoc]; exact mul_le_mul_left' bd _

def contactTransfers {a n : ℕ} (external : Fin a → Frequency) (p : Fin n → Frequency) :=
  Fin.append external (Fin.append p (fun i => -(p i)))

theorem contact_transfers_budget {a n : ℕ} (external : Fin a → Frequency) (p : Fin n → Frequency) (j : Fin 4) :
    (∏ t,markScale (contactTransfers external p t j)) =
      (∏ t, markScale (external t j))*(∏ t, markScale (p t j)*markScale (p t j)) := by
  rw [Fin.prod_univ_add]
  simp only [contactTransfers,Fin.append_left,Fin.append_right]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,markScale_neg,prod_mul_distrib]

def sewnContact {a : ℕ} (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (j : Fin 4) (s : Bool)
    (external : Fin a → Frequency) (n : ℕ) (H : ℝ) : ℝ≥0∞ :=
  ∑' p : Fin n → Frequency, (∏ e, photonEntry (wilsonVisitedMatrix H) j j (p e)) *
    ∑' k, ENNReal.ofReal ‖contactAmplitude m w ρ j s (contactTransfers external p) k‖

theorem sewn_contact_budget {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2) (j : Fin 4) (s : Bool)
    {a : ℕ} (external : Fin a → Frequency) (n : ℕ) :
    ∃ M : ℝ≥0∞, M<⊤ ∧ ∀ H, 0≤H → sewnContact m w ρ j s external n H ≤ M*(8*wilsonPhotonBudget (wilsonVisitedMatrix H))^n := by
  obtain ⟨K,finite,budget⟩ := contact_budget hm hw ρ sm supp (a+(n+n))
  let E := ∏ t, markScale (external t j)
  have he : 0≤E := prod_nonneg fun _ _ => (markScale_pos _).le
  refine ⟨K*ENNReal.ofReal E,ENNReal.mul_lt_top finite ENNReal.ofReal_lt_top,?_⟩
  intro H pos
  unfold sewnContact
  let T := fun p : Fin n → Frequency => (∏ t,markScale (p t j)*markScale (p t j))
  let D := wilsonVisitedMatrix H
  let cost := fun p : Fin n → Frequency => ∏ e, photonEntry D j j (p e)
  have bound (p : Fin n → Frequency) := budget j s (contactTransfers external p)
  calc
    _ ≤ ∑' p, (K*ENNReal.ofReal E)*(cost p*ENNReal.ofReal (T p)) := by
      apply ENNReal.tsum_le_tsum; intro p
      apply (mul_le_mul_left' (bound p) (cost p)).trans_eq
      rw [contact_transfers_budget,ENNReal.ofReal_mul he]
      dsimp only [T,E]; ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (photon_edge_sum (fun p _ => wilson_visited_matrix_positive pos p)
        (fun _ : Fin n => j) (fun _ => j)) _

/-- Every internal photon is sewn with the visited covariance of the
same normal return. All fixed external marks lie on this oriented contact.
Each charged spin trace is integrated over the original four lengths before
absolute values and the joint sums over charged and photon momentum. -/
theorem sewn_contact_finite {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j, ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (supp : ∀ j, Function.support (ρ j)⊆Icc (1:ℝ) 2) (j : Fin 4) (s : Bool)
    {a : ℕ} (external : Fin a → Frequency) (n : ℕ) :
    (∫⁻ H in Ioi (0:ℝ), sewnContact m w ρ j s external n H ∂wilsonNormalReturnMeasure d)<⊤ := by
  obtain ⟨M,fin,bound⟩ := sewn_contact_budget hm hw ρ sm supp j s external n
  exact wilson_derived_graph_depth hd n _ fin (fun H pos => bound H pos.le)

end UV.WilsonWiener

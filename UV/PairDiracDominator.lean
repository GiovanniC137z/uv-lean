import UV.PairDiracPrescription

/-! An integrable contour majorant on every bounded set of
Hermitian backgrounds, for each finite set of labels. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]

theorem ray_int : Integrable (fun w : ℝ => ray w^2) := by
  simp only [ray_sq]
  exact Integrable.of_integral_ne_zero (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)

theorem rim_ray (w : ℝ) (s : Bool) : ‖rim w s‖⁻¹=ray w := by
  simpa using rim_abs w 0 s

omit [Nonempty J] in
theorem sub_identity {B : Mat J} (h : IsHermitian B) (z : Line) :
    blockR z B-(param z)⁻¹ • 1=(param z)⁻¹ • (B*blockR z B) := by
  have hi := block_id h z
  rw [blockGap,sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at hi
  have hp : param z≠0 := rim_ne _ _
  have e := congrArg (fun A : Mat J => (param z)⁻¹ • A) hi
  dsimp only at e
  rw [inv_smul_smul₀ hp,smul_add] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem raw_bound (V : ι → Mat J) (S : Finset ι)
    {B : Mat J} (h : IsHermitian B) {R : ℝ} (hr : ‖B‖≤R) (w : ℝ) (s : Bool) :
    ‖response (w,s) B V [false] S -
      (if S=∅ then (rim w s)⁻¹ • (1 : Mat J) else 0)‖ ≤
      ((1+R)^2*(1+costPacket V [false] S)) * ray w^2 := by
  have hr' := (norm_nonneg _).trans hr
  have hn := (norm_nonneg _).trans (response_bound h V (w,s) [false] S)
  have ha : 0≤ray w := (ray_pos w).le
  by_cases hs : S=∅
  · rw [if_pos hs,hs,response_singleton]
    change ‖blockR (w,s) B-(param (w,s))⁻¹ • 1‖≤_
    rw [sub_identity h,norm_smul,norm_inv,param,rim_ray]
    have hb := block_tail h (w,s)
    change ‖blockR (w,s) B‖≤(1+‖B‖)*ray w at hb
    subst S
    apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) ha).trans
    calc
      _ ≤ ray w*(R*((1+R)*ray w)) := by gcongr;exact hb.trans (by gcongr)
      _ = (R*(1+R))*ray w^2 := by ring
      _ ≤ _ := by
        rw [sq (1+R),mul_assoc (1+R) (1+R)]
        gcongr
        · linarith
        · exact le_mul_of_one_le_right (by linarith) (by linarith)
  · rw [if_neg hs,sub_zero]
    apply (open_bound h V (w,s) S hs).trans
    rw [mul_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
      hn (sq_nonneg _)) (sq_nonneg _)

theorem part_dom (D : Rule) (V : ι → Mat J) (S : Finset ι) (R : ℝ) :
    ∃ g : ℝ → ℝ,Integrable g ∧
      ∀ B : Mat J,IsHermitian B → ‖B‖≤R → ∀ s w,‖part D s B V S w‖≤g w := by
  cases D with
  | closed =>
    refine ⟨_,costR_int.mul_const (costPacket V packet S),fun B h _ s w => ?_⟩
    simp only [part,mult,profile,base,zero_smul,ite_self,sub_zero,norm_smul]
    have hw : ‖weight (rim w s)‖ ≤ costR w := by
      simpa only [rim,point_re] using weight_bound _ (rim_mem w s)
    exact mul_le_mul hw (response_bound h V (w,s) packet S) (norm_nonneg _) (costR_pos _)
  | charged f hf =>
    obtain ⟨C,hc⟩ := hf.2
    refine ⟨_,(ray_int.const_mul ((1+R)^2*(1+costPacket V [false] S))).const_mul C,
      fun B h hr s w => ?_⟩
    rw [part,norm_smul]
    exact mul_le_mul (hc _ (rim_mem w s)) (raw_bound V S h hr w s)
      (norm_nonneg _) ((norm_nonneg _).trans (hc _ (rim_mem w s)))

theorem part_int (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (S : Finset ι) (s : Bool) : Integrable (part D s B V S) := by
  obtain ⟨_,hg,he⟩ := part_dom D V S ‖B‖
  exact hg.mono' (part_cont D h V S s).aestronglyMeasurable (ae_of_all _ (he B h le_rfl s))

end UV.PairPlane.Diagonal

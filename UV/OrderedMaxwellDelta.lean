import UV.OrderedMaxwellOrders
import UV.ContinueOrderedCurrentVertexConservation

/-! Evaluate the relative momentum delta on the same grounded incidence
basis used in the ordered graph integrals. The tree measure cancels all
but one Fourier weight per chord. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane Matrix
open scoped Classical RealInnerProductSpace SchwartzMap
namespace UV.OrderedMaxwell

variable {n p : ℕ} (L : Word p n) (hp : proper L)

theorem tree_size : Fintype.card (tree L hp).tree = n := by
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    (Module.finrank_eq_card_basis (tree L hp).basis).symm

def enumeration : Fin n ≃ (tree L hp).tree :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (tree_size L hp).symm)

def start (i : Fin n) := src L (enumeration L hp i)
def finish (i : Fin n) := dst L (enumeration L hp i)

theorem spanning : (groundedSupportGraph (start L hp) (finish L hp)).IsTree := by
  rw [←grounded_incidence_injective_iff_tree _ _ (by simp [Nat.card_eq_fintype_card]),
    mulVec_injective_iff_isUnit,←linearIndependent_rows_iff_isUnit]
  have h := (tree L hp).basis.linearIndependent.comp (enumeration L hp) (enumeration L hp).injective
  simp only [Function.comp_def,WilsonIncidenceBasis.edge_eq] at h
  exact h

def free (b : Fin n → OSFourSpace) (q : (tree L hp).Chord → OSFourSpace) : RelativeVertexSpace n :=
  WithLp.toLp 2 fun i => b i.1 i.2 -
    ∑ c : (tree L hp).Chord, q c i.2 * groundedNetworkIncidence (src L) (dst L) c i.1

def solved (b : Fin n → OSFourSpace) (q : (tree L hp).Chord → OSFourSpace) : RelativeVertexSpace n :=
  WithLp.toLp 2 fun i => (tree L hp).flow b q (enumeration L hp i.1) i.2

theorem tree_adjoint (b : Fin n → OSFourSpace) (q : (tree L hp).Chord → OSFourSpace) :
    (relativeVertexIncidence (start L hp) (finish L hp)).adjoint (solved L hp b q) = free L hp b q := by
  let A := groundedNetworkIncidence (start L hp) (finish L hp) |>.kronecker (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let B := tree L hp
  have he : (relativeVertexIncidence (start L hp) (finish L hp)).adjoint =
      toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (star A) :=
    (map_star (toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)) A).symm
  rw [he]
  ext ⟨i,j⟩
  change (toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (star A) (solved L hp b q)) (i,j) = _
  simp only [solved,toEuclideanCLM_toLp,PiLp.toLp_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.star_apply,star_trivial,A,Matrix.kronecker,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,mul_ite,
    mul_one,mul_zero,zero_mul,sum_ite_eq',mem_univ,if_true,free]
  have hf := B.balance b q j
  rw [←Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ B.tree)] at hf
  rw [show Subtype.fintype (fun e => e ∈ B.tree) = Finset.Subtype.fintype B.tree from Subsingleton.elim _ _] at hf
  have hc := congrFun (eq_sub_of_add_eq hf) i
  simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,B.chord_flow] at hc
  refine Eq.trans ?_ hc
  rw [←Equiv.sum_comp (enumeration L hp)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem delta (b : Fin n → OSFourSpace) (q : (tree L hp).Chord → OSFourSpace)
    (f : 𝓢(RelativeVertexSpace n,ℂ)) :
    let D := relativeVertexIncidence (start L hp) (finish L hp)
    ((2*Real.pi)^(4*n))⁻¹ • (∫ y, Complex.exp ((⟪y,free L hp b q⟫ : ℝ) * Complex.I) *
        vertexPacketTransform f (D y)) = f (solved L hp b q) := by
  intro D
  obtain ⟨k,⟨hk,hf⟩,_⟩ := relative_vertex_fourier_delta _ _ (spanning L hp) (free L hp b q) f
  have ha : Function.Injective D.adjoint := by
    have hd : D.det ≠ 0 := (relative_vertex_incidence_det _ _ (spanning L hp)).trans_ne one_ne_zero
    let e := D.toContinuousLinearEquivOfDetNeZero hd
    let J := (e.symm : RelativeVertexSpace n →L[ℝ] RelativeVertexSpace n)
    have hL : D.comp J = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext e.apply_symm_apply
    have hleft : J.adjoint.comp D.adjoint = ContinuousLinearMap.id ℝ _ := by
      rw [←ContinuousLinearMap.adjoint_comp,hL,ContinuousLinearMap.adjoint_id]
    exact Function.LeftInverse.injective (show Function.LeftInverse J.adjoint D.adjoint from
      fun x => DFunLike.congr_fun hleft x)
  exact hf.trans (congrArg f (ha (hk.trans (tree_adjoint L hp b q).symm)))


theorem chords : n+Fintype.card (tree L hp).Chord = p := by
  unfold WilsonIncidenceBasis.Chord
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  rw [tree_size]
  exact Nat.add_sub_of_le (order_cap L hp)

theorem weight :
    ((2*Real.pi)^(4*n):ℝ) * ((2*Real.pi)^(-4:ℤ):ℝ)^p =
      ((2*Real.pi)^(-4:ℤ):ℝ)^Fintype.card (tree L hp).Chord := by
  have h : 2 * Real.pi ≠ 0 := by positivity
  have hh := congrArg (fun j : ℕ => ((2*Real.pi)^(-4:ℤ):ℝ)^j) (chords L hp)
  simp only [pow_add] at hh
  rw [←hh,←mul_assoc,pow_mul]
  have hz : ((2*Real.pi)^(-4:ℤ):ℝ) = ((2*Real.pi)^4:ℝ)⁻¹ := by rw [_root_.zpow_neg]; rfl
  rw [hz, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h)),one_mul]

end UV.OrderedMaxwell

import UV.RestShellFiveCoordinates
import UV.ContinueWilsonSpinNorm

/-! A regular off-shell Ward vertex on the four-dimensional Euclidean
sector plane. Polarizations are actual vectors. Contracting the matrix
vertex with the transfer gives the free inverse difference. -/
noncomputable section
namespace UV.RestShell
open UV.SectorPlane UV.HeatMaxwell Real Filter Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology

def symbolVector (m : ℝ) (P Q : Euclidean) :=
  (1+‖Q‖^2/(4*m^2)) • Q + (⟪P,Q⟫/m^2) • P

def symbolScalar (m : ℝ) (P Q : Euclidean) :=
  virtuality m (‖Q‖^2) + ⟪P,Q⟫^2/m^2

theorem vertex_symbol (m : ℝ) (P Q : Euclidean) :
    ⟪Q,symbolVector m P Q⟫=symbolScalar m P Q ∧ 0≤symbolScalar m P Q := by
  constructor
  · simp only [symbolVector,symbolScalar,virtuality,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm Q P]; ring
  · unfold symbolScalar virtuality; positivity

def slash (q : Euclidean) := diracSlash (heatSectorCoordinates q)

def vertex (L m : ℝ) (P Q u : Euclidean) : DiracMatrix :=
  let Z := symbolScalar m P Q
  slash u + wardQuotient L Z • ((Z:ℂ) • slash u -
    (⟪u,symbolVector m P Q⟫:ℂ) • slash Q)

theorem vertex_ward (L m : ℝ) (P Q : Euclidean) : vertex L m P Q Q=slash Q := by
  simp [vertex,(vertex_symbol m P Q).1]

theorem free_inverse_difference (L m : ℝ) (k k' : Euclidean) :
    Complex.I • vertex L m ((1/2:ℝ) • (k'+k)) (k'-k) (k'-k) =
      freeDiracSymbol m (heatSectorCoordinates k') - freeDiracSymbol m (heatSectorCoordinates k) := by
  rw [vertex_ward,slash,map_sub]
  have add := diracSlash_add (heatSectorCoordinates k'-heatSectorCoordinates k) (heatSectorCoordinates k)
  rw [sub_add_cancel] at add
  rw [show diracSlash (heatSectorCoordinates k'-heatSectorCoordinates k)=
      diracSlash (heatSectorCoordinates k')-diracSlash (heatSectorCoordinates k) by rw [add]; abel]
  simp only [freeDiracSymbol,smul_sub]; abel

theorem vertex_origin (L m : ℝ) (P u : Euclidean) : vertex L m P 0 u=slash u := by
  simp [vertex,symbolScalar,symbolVector,virtuality]

theorem vertex_symmetric (L m : ℝ) (P Q u : Euclidean) :
    vertex L m P (-Q) u=vertex L m P Q u := by
  have b : symbolVector m P (-Q) = -symbolVector m P Q := by
    simp only [symbolVector,norm_neg,inner_neg_right,neg_div,smul_neg,neg_smul,neg_add_rev]; abel
  have z : symbolScalar m P (-Q)=symbolScalar m P Q := by simp only [symbolScalar,norm_neg,inner_neg_right,neg_sq]
  have s : slash (-Q)= -slash Q := by
    change diracSlash (heatSectorCoordinates (-Q))=_
    rw [map_neg,show -heatSectorCoordinates Q=(-1:ℝ) • heatSectorCoordinates Q by simp,diracSlash_real_smul]
    simp [slash]
  simp only [vertex,b,z,s,inner_neg_right,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]

theorem vertex_continuous (L m : ℝ) : Continuous (fun z : (Euclidean × Euclidean) × Euclidean =>
    vertex L m z.1.1 z.1.2 z.2) := by
  have cSlash : Continuous slash := by
    unfold slash diracSlash; fun_prop
  have cD := (wardQuotient_entire L).continuous
  unfold vertex symbolScalar virtuality symbolVector
  fun_prop

/-- In a direction transverse to both incident vectors the tensor reduces
to the actual ball form factor times the undamped Clifford vertex. -/
theorem transverse_vertex (L m : ℝ) (P Q : Euclidean) (u : UnitVector Euclidean)
    (hq : ⟪u.val,Q⟫=0) (hp : ⟪u.val,P⟫=0) :
    vertex L m P Q u.val=squaredMark L (symbolScalar m P Q) • slash u.val := by
  have hb : ⟪u.val,symbolVector m P Q⟫=0 := by
    rw [symbolVector,inner_add_right,real_inner_smul_right,real_inner_smul_right,hq,hp]; ring
  simp only [vertex,hb,Complex.ofReal_zero,zero_smul,sub_zero,smul_smul]
  rw [mul_comm (wardQuotient L _), (wardQuotient_spec L _).2]
  module

/-- The same lower bound holds on a whole slab of loop momenta.
Only the component of P seen by Q enters the scalar form factor. -/
theorem hard_slab (L m : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ P Q : Euclidean, ‖Q‖<δ → |⟪P,Q⟫|<δ →
      ∀ u : UnitVector Euclidean, ⟪u.val,Q⟫=0 → ⟪u.val,P⟫=0 →
        1/2 ≤ ‖vertex L m P Q u.val‖ := by
  let f := fun z : Euclidean × ℝ =>
    ‖squaredMark L (virtuality m (‖z.1‖^2)+z.2^2/m^2 : ℝ)‖
  have cont : Continuous f := by
    have c := (squaredMark_entire L).continuous
    dsimp [f,virtuality]; fun_prop
  have zero : f 0=1 := by simp [f,virtuality]
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (cont.continuousAt.preimage_mem_nhds
    (lt_mem_nhds (show (1/2:ℝ)<f 0 by rw [zero]; norm_num)))
  refine ⟨δ,hδ,fun P Q hQ hPQ u hu hP => ?_⟩
  have bound : 1/2<f (Q,⟪P,Q⟫) := hd (by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro hQ hPQ :
      (Q,⟪P,Q⟫) ∈ Metric.ball 0 δ)
  rw [transverse_vertex L m P Q u hu hP,norm_smul,slash,wilson_slash_opnorm,
    heatSectorCoordinates.norm_map,u.property,mul_one]
  exact bound.le

/-- Orthogonal rays stay in the slab at every real ray parameter. -/
theorem hard_direction (L m : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ Q : Euclidean, ‖Q‖<δ →
      ∀ n u : UnitVector Euclidean, ⟪n.val,Q⟫=0 → ⟪u.val,Q⟫=0 → ⟪u.val,n.val⟫=0 →
        ∀ t : ℝ, 1/2 ≤ ‖vertex L m (t • n.val) Q u.val‖ := by
  obtain ⟨δ,hδ,hs⟩ := hard_slab L m
  exact ⟨δ,hδ,fun Q hQ n u hn hu hun t => hs (t • n.val) Q hQ
    (by rw [real_inner_smul_left,hn,mul_zero,abs_zero]; exact hδ) u hu (by rw [real_inner_smul_right,hun,mul_zero])⟩

private def sectorAxis (i : Fin 4) : UnitVector Euclidean :=
  ⟨heatSectorCoordinates.symm (EuclideanSpace.basisFun (Fin 4) ℝ i),
   by rw [heatSectorCoordinates.symm.norm_map]; exact (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i⟩

private theorem axes_orth {i j : Fin 4} (h : i≠j) : ⟪(sectorAxis i).val,(sectorAxis j).val⟫=0 :=
  (heatSectorCoordinates.symm.inner_map_map _ _).trans ((EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.inner_eq_zero h)

/-- The hard momenta can exceed any requested cutoff at every sufficiently
small nonzero transfer along a fixed unit direction. -/
theorem hard_ray_witness (L m : ℝ) :
    ∃ (axis u : UnitVector Euclidean) (δ : ℝ), 0<δ ∧
      ∀ x : ℝ, 0<x → x<δ → ∀ R : ℝ, ∃ P : Euclidean, R<‖P‖ ∧
        1/2 ≤ ‖vertex L m P (x • axis.val) u.val‖ := by
  obtain ⟨δ,hδ,hs⟩ := hard_direction L m
  refine ⟨sectorAxis 0,sectorAxis 1,δ,hδ,fun x hx hδx R => ?_⟩
  let t := |R|+1
  have ht : 0<t := by dsimp [t]; positivity
  refine ⟨t • (sectorAxis 2).val,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ht.le,(sectorAxis 2).property,mul_one]
    dsimp [t]; linarith [le_abs_self R]
  · apply hs (x • (sectorAxis 0).val) (by simpa [norm_smul,Real.norm_of_nonneg hx.le,
      (sectorAxis 0).property] using hδx) (sectorAxis 2) (sectorAxis 1)
    · rw [real_inner_smul_right,axes_orth (by decide),mul_zero]
    · rw [real_inner_smul_right,axes_orth (by decide),mul_zero]
    · exact axes_orth (by decide)

end UV.RestShell

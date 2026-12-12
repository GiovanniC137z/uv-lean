import UV.WilsonSmoothOpen

/-! Assembly of all graph summands directly from the number of probes
and electric marks. The carrier index is a disjoint sum of products of
all intermediate momenta and spins. No derivatives occur in the graph
definitions. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Place the labelled insertions with replacement. Each choice has its
own index, including repeated visits on the same factor. -/
def place (W : I→ℕ→Series) : ℕ → (I→ℕ) → Series
  | 0,c => Series.joint fun i => W i (c i)
  | n+1,c => Series.total fun i => place W n (Function.update c i (c i+1))

def openLine (m w : ℝ) (u v : ChargedSpace) (p : ℕ) :=
  Series.plus ((openMarkWords p).map (word m w u v))

def external (m w : ℝ) (u v : J→ChargedSpace) (p : ℕ) :=
  Series.total fun σ : Equiv.Perm J =>
    (Series.constant ((Equiv.Perm.sign σ:ℤ):ℂ)).mul (place (fun i => openLine m w (u (σ i)) (v i)) p 0)

def vacuum (m w : ℝ) (p : ℕ) :=
  (Series.single (Poly.coeff fun g => (wilsonZeroPhotonWeight m w (lengths g):ℂ))).mul
    (Series.total fun c : OrderedFinpartition p => Series.joint fun j => connected m w (c.partSize j))

def graphs (m w : ℝ) (u v : J→ChargedSpace) (p : ℕ) :=
  place (fun b : Bool => if b then vacuum m w else external m w u v) p 0

variable (L : Law) {m w : ℝ} (hm : 0<m) (hw : 0≤w)

theorem place_sound {W : I→ℕ→Series} {F : I→ℕ→PreparedSample→ℂ}
    (sw : ∀ i k,Series.sound L (W i k) (F i k)) (p : ℕ) (c : I→ℕ) :
    Series.sound L (place W p c) (fun y => placeMarks (fun i k => F i k y) p c) := by
  induction p generalizing c with
  | zero => exact Series.sound.joint fun i => sw i (c i)
  | succ p ih => exact Series.sound.total fun i => ih (Function.update c i (c i+1))

private theorem plus_mem {ι : Type} {p : ι→Series} {f : ι→PreparedSample→ℂ}
    (s : List ι) (hp : ∀ i ∈ s,Series.sound L (p i) (f i)) :
    Series.sound L (Series.plus (s.map p)) (fun y => (s.map fun i => f i y).sum) := by
  induction s with
  | nil => exact Series.sound.const L 0
  | cons i s ih => exact (hp i List.mem_cons_self).add (ih fun j hj => hp j (List.mem_cons_of_mem _ hj))

open private UV.WilsonCharge.readProbe from UV.WilsonChargeElectricProbes
omit [Fintype J] [DecidableEq J] in
theorem openLine_sound (u v : J→ChargedSpace) (i k : J) (p : ℕ) :
    Series.sound L (openLine m w (u i) (v k) p) (readOn L fun y a =>
      electricOpenMatrix hm hw (h y) (meas L y) a u v p 0 i k) := by
  apply (plus_mem L (openMarkWords p) (fun t ht => word_sound L hm hw (u i) (v k) t
    (open_mark_degree ht).2)).congr
  filter_upwards [good L] with y a
  simp only [readOn,dif_pos a]
  let r := UV.WilsonCharge.readProbe (u i) (v k)
  let M := openMarkedWord (R L m w y a) (H L m w y a) (principalDivision hm hw)
  exact (show r ((openMarkWords p).map M).sum=((openMarkWords p).map fun i => r (M i)).sum by
    rw [map_list_sum,List.map_map]; rfl).symm

theorem external_sound (u v : J→ChargedSpace) (p : ℕ) :
    Series.sound L (external m w u v p) (readOn L fun y a =>
      determinantMarks (fun i => electricOpenMatrix hm hw (h y) (meas L y) a u v i 0) p) := by
  apply (Series.sound.total fun σ : Equiv.Perm J =>
    (Series.sound.const L ((Equiv.Perm.sign σ:ℤ):ℂ)).mul
      (place_sound L (fun i k => openLine_sound L hm hw u v (σ i) i k) p 0)).congr
  filter_upwards [good L] with y a
  simp only [readOn,dif_pos a,Pi.mul_apply,determinantMarks]

theorem vacuum_sound (p : ℕ) :
    Series.sound L (vacuum m w p) (readOn L fun y a =>
      (wilsonZeroPhotonWeight m w (h y):ℂ) * ∑ c : OrderedFinpartition p,∏ j,
        connectedElectricJet hm hw (h y) (lo y) (meas L y) a (c.partSize j)) := by
  obtain ⟨cont,_,C,_,cap⟩ := zero_weight_on_length_box hm hw
  have b : Bounded (fun g => (wilsonZeroPhotonWeight m w (lengths g):ℂ)) :=
    ⟨cont.measurable.comp measurable_snd,C,fun g => (cap g.2).2⟩
  apply ((Series.sound.coeff L b).mul (Series.sound.total fun c : OrderedFinpartition p =>
    Series.sound.joint fun j => connected_sound L hm hw (c.partSize j))).congr
  filter_upwards [good L] with y a
  simp only [readOn,dif_pos a,Pi.mul_apply,h]

/-- A single absolute series for every sample derivative. Its majorant
has all finite moments under the shared physical probability law. -/
theorem graphs_sound (u v : J→ChargedSpace) (p : ℕ) :
    Series.sound L (graphs m w u v p) (preparedProbeOrder hm hw L.hZ u v p) := by
  let f := fun b : Bool => if b then fun k => readOn L fun y a =>
      (wilsonZeroPhotonWeight m w (h y):ℂ) * ∑ c : OrderedFinpartition k,∏ j,
        connectedElectricJet hm hw (h y) (lo y) (meas L y) a (c.partSize j)
    else fun k => readOn L fun y a => determinantMarks
      (fun i => electricOpenMatrix hm hw (h y) (meas L y) a u v i 0) k
  have pair (b : Bool) (k : ℕ) :
      Series.sound L ((if b then vacuum m w else external m w u v) k) (f b k) := by
    cases b
    · exact external_sound L hm hw u v k
    · exact vacuum_sound L hm hw k
  apply (place_sound L pair p 0).congr
  filter_upwards [good L] with y a
  unfold preparedProbeOrder
  dsimp only
  split
  case isFalse ha => exact (ha a).elim
  apply congrArg (fun W => placeMarks W p 0)
  funext b k
  cases b <;> simp only [f,Bool.false_eq_true,if_false,if_true,readOn,dif_pos a] <;> rfl

end UV.WilsonCharge.Bare

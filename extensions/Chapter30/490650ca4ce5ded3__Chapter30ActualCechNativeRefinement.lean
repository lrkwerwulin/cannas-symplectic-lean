import CannasHarness.Chapter30ActualCechPrimitiveIndependence

/-! Explicit comparison operations on a genuine open cover:
same curvature after locally constant coboundary change and
refinement, and sum of curvatures for a sum of genuine
Čech descents. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
  {U : ι→Set B} {V : κ→Set B}
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def BookNativeCechRealTwo.refineCover (n : BookNativeCechRealTwo U)
    (r : κ→ι) (h : ∀ i,V i⊆U (r i)) : BookNativeCechRealTwo V where
  coeff := fun i j k => n.coeff (r i) (r j) (r k)
  cocycle i j k l x hi hj hk hl :=
    n.cocycle (r i) (r j) (r k) (r l) x (h i hi) (h j hj) (h k hk) (h l hl)
  local_constant i j k x hi hj hk :=
    n.local_constant (r i) (r j) (r k) x (h i hi) (h j hj) (h k hk)

def BookNativeCechRealTwo.add (a b : BookNativeCechRealTwo U) : BookNativeCechRealTwo U where
  coeff := fun i j k => a.coeff i j k + b.coeff i j k
  cocycle i j k l x hi hj hk hl := by
    have ha := a.cocycle i j k l x hi hj hk hl
    have hb := b.cocycle i j k l x hi hj hk hl
    simp only [bookCechDeltaTwo,Pi.add_apply] at ha hb ⊢
    linarith
  local_constant i j k x hi hj hk := by
    filter_upwards [a.local_constant i j k x hi hj hk,b.local_constant i j k x hi hj hk] with y ha hb
    change a.coeff i j k y + b.coeff i j k y=a.coeff i j k x+b.coeff i j k x
    exact congrArg₂ (·+·) ha hb

def BookNativeCechDescent.refineCover {n : BookNativeCechRealTwo U}
    (d : BookNativeCechDescent (E:=E) n) (r : κ→ι) (h : ∀ i,V i⊆U (r i)) :
    BookNativeCechDescent (E:=E) (n.refineCover r h) where
  logs := fun i j => d.logs (r i) (r j)
  logsSmooth i j := (d.logsSmooth (r i) (r j)).mono (fun _ hx => ⟨h i hx.1,h j hx.2⟩)
  logsDelta i j k x hi hj hk := d.logsDelta (r i) (r j) (r k) x (h i hi) (h j hj) (h k hk)
  localForm := fun i => d.localForm (r i)
  localSmooth i := book_native_cech_form_smoothOn_mono _ (d.localSmooth (r i)) (h i)
  localDelta i j x hi hj := d.localDelta (r i) (r j) x (h i hi) (h j hj)
  curvature := d.curvature
  curvatureSmooth := d.curvatureSmooth
  curvatureClosed := d.curvatureClosed
  curvatureOnPatch i x hx := d.curvatureOnPatch (r i) x (h i hx)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]

/-- The real extension of an integral coboundary changes the
logs but leaves the actual local one-forms and curvature
unchanged, because those correction logs are locally constant. -/
def BookNativeCechDescent.changeLocallyConstant {n m : BookNativeCechRealTwo U}
    (hU : ∀ i,IsOpen (U i)) (d : BookNativeCechDescent (E:=E) n)
    (b : ι→ι→B→ℝ)
    (hb : ∀ i j x,x∈U i → x∈U j → b i j =ᶠ[𝓝 x] fun _ => b i j x)
    (hδ : ∀ i j k x,x∈U i → x∈U j → x∈U k →
      m.coeff i j k x - n.coeff i j k x=bookCechDeltaOne b i j k x) :
    BookNativeCechDescent (E:=E) m where
  logs := fun i j => d.logs i j+b i j
  logsSmooth i j := (d.logsSmooth i j).add (by
    intro x hx
    exact ((contMDiffAt_const (I:=IB) (I':=IR) (n:=∞) (c:=b i j x)).congr_of_eventuallyEq
      (hb i j x hx.1 hx.2)).contMDiffWithinAt)
  logsDelta i j k x hi hj hk := by
    have h := d.logsDelta i j k x hi hj hk
    have h' := hδ i j k x hi hj hk
    simp only [bookCechDeltaOne,Pi.add_apply] at h h' ⊢
    linarith
  localForm := d.localForm
  localSmooth := d.localSmooth
  localDelta i j x hi hj := by
    have hbs : ContMDiffOn IB IR ∞ (b i j) (U i∩U j) := by
      intro y hy
      exact ((contMDiffAt_const (I:=IB) (I':=IR) (n:=∞) (c:=b i j y)).congr_of_eventuallyEq
        (hb i j y hy.1 hy.2)).contMDiffWithinAt
    rw [book_native_cech_differential_add_at _ _ _ ((hU i).inter (hU j)) (d.logsSmooth i j)
      hbs x ⟨hi,hj⟩,book_native_cech_differential_of_local_constant _ x (hb i j x hi hj),
      add_zero]
    exact d.localDelta i j x hi hj
  curvature := d.curvature
  curvatureSmooth := d.curvatureSmooth
  curvatureClosed := d.curvatureClosed
  curvatureOnPatch := d.curvatureOnPatch

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B] in
theorem book_native_cech_patch_exterior_add {k : ℕ}
    (A C : Form E B k) (W : Set B) (hW : IsOpen W)
    (hA : A.IsSmoothOn W) (hC : C.IsSmoothOn W) (x : B) (hx : x∈W) :
    Form.exteriorDerivative (A+C) x=Form.exteriorDerivative A x+Form.exteriorDerivative C x := by
  have h := book_native_cech_patch_exterior_sub (A+C) C W hW
    (book_native_cech_form_add_smoothOn A C W hA hC) hC x hx
  rw [add_sub_cancel_right A C] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def BookNativeCechDescent.add {n m : BookNativeCechRealTwo U} (hU : ∀ i,IsOpen (U i))
    (a : BookNativeCechDescent (E:=E) n) (b : BookNativeCechDescent (E:=E) m) :
    BookNativeCechDescent (E:=E) (n.add m) := by
  let F := a.curvature + b.curvature
  have hF : F.IsSmooth := (book_native_cech_smoothOn_univ F).mp
    (book_native_cech_form_add_smoothOn a.curvature b.curvature univ
      ((book_native_cech_smoothOn_univ a.curvature).mpr a.curvatureSmooth)
      ((book_native_cech_smoothOn_univ b.curvature).mpr b.curvatureSmooth))
  have hFc : F.IsClosed := by
    apply book_native_cech_closed_of_exterior_zero F hF
    intro x
    change Form.exteriorDerivative (a.curvature+b.curvature) x=0
    rw [book_native_cech_patch_exterior_add _ _ univ isOpen_univ
      ((book_native_cech_smoothOn_univ _).mpr a.curvatureSmooth)
      ((book_native_cech_smoothOn_univ _).mpr b.curvatureSmooth) x (mem_univ x),
      book_native_cech_exterior_at_of_closed _ a.curvatureClosed,
      book_native_cech_exterior_at_of_closed _ b.curvatureClosed,zero_add]
  refine ⟨fun i j => a.logs i j+b.logs i j,fun i j => (a.logsSmooth i j).add (b.logsSmooth i j),
    ?_,fun i => a.localForm i+b.localForm i,
    fun i => book_native_cech_form_add_smoothOn _ _ _ (a.localSmooth i) (b.localSmooth i),
    ?_,F,hF,hFc,?_⟩
  · intro i j k x hi hj hk
    have ha := a.logsDelta i j k x hi hj hk
    have hb := b.logsDelta i j k x hi hj hk
    simp only [bookCechDeltaOne,BookNativeCechRealTwo.add,Pi.add_apply] at ha hb ⊢
    linarith
  · intro i j x hi hj
    change (a.localForm j x+b.localForm j x)-(a.localForm i x+b.localForm i x)=_
    rw [book_native_cech_differential_add_at _ _ _ ((hU i).inter (hU j))
      (a.logsSmooth i j) (b.logsSmooth i j) x ⟨hi,hj⟩,←a.localDelta i j x hi hj,←b.localDelta i j x hi hj]
    abel
  · intro i x hx
    rw [book_native_cech_patch_exterior_add _ _ _ (hU i) (a.localSmooth i) (b.localSmooth i) x hx,
      a.curvatureOnPatch i x hx,b.curvatureOnPatch i x hx]
    rfl

/-- Actual independence across a common refinement with a
locally constant coboundary. Neither representatives nor the
smooth global primitive are identified by fiat. -/
theorem book_native_cech_common_refinement_exact_difference
    {n : BookNativeCechRealTwo U} {m : BookNativeCechRealTwo V}
    (a : BookNativeCechDescent (E:=E) n) (b : BookNativeCechDescent (E:=E) m)
    {J : Type*} (W : J→Set B) (hW : ∀ i,IsOpen (W i))
    (hCov : ∀ x,∃ i,x∈W i)
    (r : J→ι) (s : J→κ) (hr : ∀ i,W i⊆U (r i)) (hs : ∀ i,W i⊆V (s i))
    (g : J→J→B→ℝ)
    (hg : ∀ i j x,x∈W i → x∈W j → g i j =ᶠ[𝓝 x] fun _ => g i j x)
    (hδ : ∀ i j k x,x∈W i → x∈W j → x∈W k →
      m.coeff (s i) (s j) (s k) x-n.coeff (r i) (r j) (r k) x=bookCechDeltaOne g i j k x) :
    ∃ θ : Form E B 1,θ.IsSmooth ∧ b.curvature-a.curvature=Form.exteriorDerivative θ := by
  let A := a.refineCover r hr
  let B' := b.refineCover s hs
  let A' := A.changeLocallyConstant (m:=m.refineCover s hs) hW g hg hδ
  exact book_native_cech_descent_exact_difference hW hCov A' B'

#print axioms BookNativeCechDescent.refineCover
#print axioms BookNativeCechDescent.changeLocallyConstant
#print axioms BookNativeCechDescent.add
#print axioms book_native_cech_common_refinement_exact_difference
end CannasHarness.Smooth.Ch30NativeChern

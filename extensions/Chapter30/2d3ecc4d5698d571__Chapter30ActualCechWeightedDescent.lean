import CannasHarness.Chapter30ActualCechPatchDifferentialAlgebra

/-! A genuine Čech 2-cocycle of locally constant real
coefficients produces a smooth closed native 2-form. Both
horizontal descents are constructed by finite actual supported
weights; the overlap and differential identities are proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A1" => (E [⋀^Fin 1]→L[ℝ]ℝ)

structure BookNativeCechRealTwo (U : ι→Set B) where
  coeff : ι→ι→ι→B→ℝ
  cocycle : ∀ i j k l x,x∈U i → x∈U j → x∈U k → x∈U l →
    bookCechDeltaTwo coeff i j k l x=0
  local_constant : ∀ i j k x,x∈U i → x∈U j → x∈U k →
    coeff i j k =ᶠ[𝓝 x] fun _ => coeff i j k x

theorem book_native_cech_real_two_smoothOn {U : ι→Set B} (n : BookNativeCechRealTwo U)
    (i j k : ι) : ContMDiffOn IB IR ∞ (n.coeff i j k) (U i∩U j∩U k) := by
  intro p hp
  exact ((contMDiffAt_const (I:=IB) (I':=IR) (n:=∞) (c:=n.coeff i j k p)).congr_of_eventuallyEq
    (n.local_constant i j k p hp.1.1 hp.1.2 hp.2)).contMDiffWithinAt

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B]

omit [FiniteDimensional ℝ E] in
/-- Zero native exterior tensor implies zero exterior derivative
in every true chart. This is the existing all-chart naturality
argument, using only the exact Chapter 16 calculus provider. -/
theorem book_native_cech_closed_of_exterior_zero {k : ℕ}
    (A : Form E B k) (hA : A.IsSmooth) (h0 : ∀ p, Form.exteriorDerivative A p=0) :
    A.IsClosed := by
  intro p y hy
  rw [← Ch16LocalExteriorCalculus.exteriorDerivative_inChart A hA p y hy]
  unfold Form.inChart Form.pullback
  rw [h0]
  ext vs
  rfl

/-- The data used in the ordinary degree-two descent, with
no prescribed cover topology or arbitrary postulated quotient
comparison. The ultimate Chern representative is negative curvature. -/
structure BookNativeCechDescent {U : ι→Set B} (n : BookNativeCechRealTwo U) where
  logs : ι→ι→B→ℝ
  logsSmooth : ∀ i j,ContMDiffOn IB IR ∞ (logs i j) (U i∩U j)
  logsDelta : ∀ i j k x,x∈U i → x∈U j → x∈U k → bookCechDeltaOne logs i j k x=n.coeff i j k x
  localForm : ι→Form E B 1
  localSmooth : ∀ i,(localForm i).IsSmoothOn (U i)
  localDelta : ∀ i j x,x∈U i → x∈U j →
    localForm j x-localForm i x=bookNativeCechDifferential (logs i j) x
  curvature : Form E B 2
  curvatureSmooth : curvature.IsSmooth
  curvatureClosed : curvature.IsClosed
  curvatureOnPatch : ∀ i x,x∈U i → Form.exteriorDerivative (localForm i) x=curvature x

variable [T2Space B] [CompactSpace B]

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem book_native_cech_differentiated_real_lift_cocycle {U : ι→Set B}
    (hU : ∀ i,IsOpen (U i)) (n : BookNativeCechRealTwo U)
    (g : ι→ι→B→ℝ) (hg : ∀ i j,ContMDiffOn IB IR ∞ (g i j) (U i∩U j))
    (h : ∀ i j k x,x∈U i → x∈U j → x∈U k → bookCechDeltaOne g i j k x=n.coeff i j k x)
    (i j k : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) :
    bookCechDeltaOne (fun i j x => (show A1 from bookNativeCechDifferential (g i j) x))
      i j k x=0 := by
  let W := U i∩U j∩U k
  have hW : IsOpen W := ((hU i).inter (hU j)).inter (hU k)
  have hx : x∈W := ⟨⟨hi,hj⟩,hk⟩
  have h₀ : ContMDiffOn IB IR ∞ (g j k) W := (hg j k).mono (fun _ hy => ⟨hy.1.2,hy.2⟩)
  have h₁ : ContMDiffOn IB IR ∞ (g i k) W := (hg i k).mono (fun _ hy => ⟨hy.1.1,hy.2⟩)
  have h₂ : ContMDiffOn IB IR ∞ (g i j) W := (hg i j).mono inter_subset_left
  have hSub := book_native_cech_differential_sub_at (E:=E) (g j k) (g i k) W hW h₀ h₁ x hx
  have hAdd := book_native_cech_differential_add_at (E:=E) (g j k-g i k) (g i j) W hW (h₀.sub h₁) h₂ x hx
  have hc : EqOn (g j k-g i k+g i j) (n.coeff i j k) W :=
    fun y hy => h i j k y hy.1.1 hy.1.2 hy.2
  have he := book_native_cech_differential_congr_at (E:=E) (g j k-g i k+g i j) (n.coeff i j k) W hW hc x hx
  have hz := book_native_cech_differential_of_local_constant (E:=E) (n.coeff i j k) x
    (n.local_constant i j k x hi hj hk)
  rw [hAdd,hSub] at he
  exact he.trans hz

def bookNativeCechWeightedPatchForm {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (g : ι→ι→B→ℝ) (i : ι) : Form E B 1 :=
  ∑ k∈w.keys,(fun x => w.weight k x • bookNativeCechDifferential (g k i) x)

theorem book_native_cech_weighted_patchForm_smoothOn {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (hU : ∀ i,IsOpen (U i))
    (g : ι→ι→B→ℝ) (hg : ∀ i j,ContMDiffOn IB IR ∞ (g i j) (U i∩U j))
    (i : ι) : (bookNativeCechWeightedPatchForm w g i).IsSmoothOn (U i) := by
  apply book_native_cech_form_sum_smoothOn
  intro k _
  exact book_native_cech_patch_weight_smoothOn (U i) (U k) (hU i) (hU k)
    (w.weight k) (w.smooth k) (w.topSupport k) _
      (book_native_cech_differential_smoothOn (U i∩U k) ((hU i).inter (hU k)) (g k i)
        ((hg k i).mono (fun _ hy => ⟨hy.2,hy.1⟩)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B] in
theorem book_native_cech_weighted_patchForm_value {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (g : ι→ι→B→ℝ) (i : ι) (x : B) :
    (show A1 from bookNativeCechWeightedPatchForm w g i x)=
      bookCechWeightOne w.toBookFiniteCechWeights
        (fun k i y => (show A1 from bookNativeCechDifferential (g k i) y)) i x := by
  rw [bookNativeCechWeightedPatchForm,bookCechWeightOne]
  exact Finset.sum_apply _ _ _

/-- Actual finite-weight construction of the descent from
the original Čech 2-cocycle, on a compact smooth base.
The resulting ordinary smooth closed representative is not
supplied as an input. -/
theorem exists_book_native_cech_descent
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    (n : BookNativeCechRealTwo U) :
    Nonempty (BookNativeCechDescent (E:=E) n) := by
  classical
  obtain ⟨w⟩ := exists_book_native_cech_smooth_weights (E:=E) U hU hCov
  let g := bookCechWeightTwo w.toBookFiniteCechWeights n.coeff
  have hg (i j : ι) : ContMDiffOn IB IR ∞ (g i j) (U i∩U j) :=
    book_native_cech_weight_two_smoothOn w hU n.coeff (book_native_cech_real_two_smoothOn n) i j
  have hδ (i j k : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) :
      bookCechDeltaOne g i j k x=n.coeff i j k x :=
    book_cech_delta_weight_two_of_cocycle w.toBookFiniteCechWeights n.coeff n.cocycle i j k x hi hj hk
  let η := bookNativeCechWeightedPatchForm w g
  have hη (i : ι) : (η i).IsSmoothOn (U i) := book_native_cech_weighted_patchForm_smoothOn w hU g hg i
  have hηδ (i j : ι) (x : B) (hi : x∈U i) (hj : x∈U j) :
      η j x-η i x=bookNativeCechDifferential (g i j) x := by
    change (show A1 from bookNativeCechWeightedPatchForm w g j x)-
      (show A1 from bookNativeCechWeightedPatchForm w g i x)=
      (show A1 from bookNativeCechDifferential (g i j) x)
    rw [book_native_cech_weighted_patchForm_value,book_native_cech_weighted_patchForm_value]
    exact book_cech_delta_weight_one_of_cocycle w.toBookFiniteCechWeights
      (fun i j x => (show A1 from bookNativeCechDifferential (g i j) x))
      (book_native_cech_differentiated_real_lift_cocycle hU n g hg hδ) i j x hi hj
  have hd (i j : ι) : EqOn (bookNativeFormView (Form.exteriorDerivative (η i)))
      (bookNativeFormView (Form.exteriorDerivative (η j))) (U i∩U j) := by
    intro x hx
    let W := U i∩U j
    have ho : IsOpen W := (hU i).inter (hU j)
    have he : EqOn (bookNativeFormView (η j-η i)) (bookNativeFormView (bookNativeCechDifferential (g i j))) W :=
      fun p hp => hηδ i j p hp.1 hp.2
    have hh := book_native_cech_patch_exterior_congr_at _ _ W ho he x hx
    rw [book_native_cech_patch_exterior_sub _ _ W ho ((book_native_cech_form_smoothOn_mono _ (hη j)) inter_subset_right)
      ((book_native_cech_form_smoothOn_mono _ (hη i)) inter_subset_left) x hx,
      book_native_cech_exterior_differential_zero W ho _ (hg i j) x hx] at hh
    exact (sub_eq_zero.mp hh).symm
  obtain ⟨β,hβ,hβe⟩ := book_native_cech_glue_smooth_open_cover U hU hCov
    (fun i => Form.exteriorDerivative (η i))
    (fun i => book_native_cech_patch_exterior_smoothOn (U i) (hU i) (η i) (hη i)) hd
  have hβ0 (x : B) : Form.exteriorDerivative β x=0 := by
    obtain ⟨i,hi⟩ := hCov x
    exact (book_native_cech_patch_exterior_congr_at β _ (U i) (hU i) (hβe i) x hi).trans
      (book_native_cech_patch_exterior_exterior_zero (η i) (U i) (hU i) (hη i) x hi)
  exact ⟨⟨g,hg,hδ,η,hη,hηδ,β,hβ,book_native_cech_closed_of_exterior_zero β hβ hβ0,
    fun i x hx => (hβe i hx).symm⟩⟩

#print axioms book_native_cech_closed_of_exterior_zero
#print axioms book_native_cech_real_two_smoothOn
#print axioms book_native_cech_differentiated_real_lift_cocycle
#print axioms book_native_cech_weighted_patchForm_smoothOn
#print axioms exists_book_native_cech_descent
end CannasHarness.Smooth.Ch30NativeChern

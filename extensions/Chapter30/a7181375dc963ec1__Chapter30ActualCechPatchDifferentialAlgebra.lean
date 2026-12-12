import CannasHarness.Chapter30ActualCechNativeScalarDifferential

/-! Differential algebra on ordinary native open patch forms:
weights, sums, the locality of d, d², and actual patch gluing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {k : ℕ}
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem book_native_cech_form_smoothOn_mono
    (A : Form E B k) {U V : Set B} (hA : A.IsSmoothOn V) (h : U⊆V) :
    A.IsSmoothOn U := fun p => (hA p).mono fun _ hx => ⟨hx.1,h hx.2⟩

theorem book_native_cech_form_add_smoothOn
    (A C : Form E B k) (U : Set B) (hA : A.IsSmoothOn U) (hC : C.IsSmoothOn U) :
    (A+C).IsSmoothOn U := by
  intro p
  have he : Form.inChart (A+C) p=Form.inChart A p+Form.inChart C p := by
    funext y
    ext v
    rfl
  rw [he]
  exact (hA p).add (hC p)

theorem book_native_cech_form_sub_smoothOn
    (A C : Form E B k) (U : Set B) (hA : A.IsSmoothOn U) (hC : C.IsSmoothOn U) :
    (A-C).IsSmoothOn U := by
  intro p
  have he : Form.inChart (A-C) p=Form.inChart A p-Form.inChart C p := by
    funext y
    ext v
    rfl
  rw [he]
  exact (hA p).sub (hC p)

theorem book_native_cech_form_sum_smoothOn (A : ι→Form E B k) (s : Finset ι)
    (U : Set B) (h : ∀ i∈s,(A i).IsSmoothOn U) : (∑ i∈s,A i).IsSmoothOn U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro p
    have h0 : Form.inChart (0:Form E B k) p = 0 := by funext y; ext v; rfl
    rw [h0]
    exact contDiffOn_const
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact book_native_cech_form_add_smoothOn _ _ U (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem book_native_cech_patch_exterior_congr_at
    (A C : Form E B k) (U : Set B) (hU : IsOpen U)
    (h : EqOn (bookNativeFormView A) (bookNativeFormView C) U) (x : B) (hx : x∈U) :
    Form.exteriorDerivative A x=Form.exteriorDerivative C x :=
  (book_native_cech_exterior_eventuallyEq A C x (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)).self_of_nhds

theorem book_native_cech_patch_exterior_sub
    (A C : Form E B k) (U : Set B) (hU : IsOpen U)
    (hA : A.IsSmoothOn U) (hC : C.IsSmoothOn U) (x : B) (hx : x∈U) :
    Form.exteriorDerivative (A-C) x=Form.exteriorDerivative A x-Form.exteriorDerivative C x := by
  let c := chartAt E x
  let y := c x
  let L : E→L[ℝ]E := mfderiv IB IB c x
  let V := c.target∩c.symm ⁻¹' U
  have hxs : x∈c.source := mem_chart_source E x
  have hy₀ : y∈c.target := c.map_source hxs
  have hy : y∈V := by
    refine ⟨hy₀,?_⟩
    change c.symm (c x) ∈ U
    simpa only [c.left_inv hxs] using hx
  have hV : IsOpen V := c.symm.isOpen_inter_preimage hU
  have hAc : DifferentiableWithinAt ℝ (Form.inChart A x) c.target y :=
    (((hA x).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).differentiableWithinAt
  have hCc : DifferentiableWithinAt ℝ (Form.inChart C x) c.target y :=
    (((hC x).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).differentiableWithinAt
  have hChart : Form.inChart (A-C) x=Form.inChart A x-Form.inChart C x := by
    funext z
    ext w
    rfl
  have hD : extDerivWithin (Form.inChart (A-C) x) c.target y=
      extDerivWithin (Form.inChart A x) c.target y-extDerivWithin (Form.inChart C x) c.target y := by
    let J := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n:=k)
    change J (fderivWithin ℝ (Form.inChart (A-C) x) c.target y)=
      J (fderivWithin ℝ (Form.inChart A x) c.target y)-J (fderivWithin ℝ (Form.inChart C x) c.target y)
    rw [hChart,fderivWithin_sub (c.open_target.uniqueDiffOn y hy₀) hAc hCc,map_sub]
  change (extDerivWithin (Form.inChart (A-C) x) c.target y).compContinuousLinearMap L=
    (extDerivWithin (Form.inChart A x) c.target y).compContinuousLinearMap L-
    (extDerivWithin (Form.inChart C x) c.target y).compContinuousLinearMap L
  rw [hD]
  ext v
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]

theorem book_native_cech_patch_exterior_exterior_zero
    (A : Form E B k) (U : Set B) (hU : IsOpen U)
    (hA : A.IsSmoothOn U) (x : B) (hx : x∈U) :
    Form.exteriorDerivative (Form.exteriorDerivative A) x=0 := by
  obtain ⟨C,hC,he⟩ := book_native_cech_patch_form_global_germ U hU A hA x hx
  have hE := book_native_cech_exterior_eventuallyEq A C x he
  exact (book_native_cech_exterior_eventuallyEq _ _ x hE).self_of_nhds.trans
    (book_native_cech_exterior_at_of_closed _ (Ch16LocalExteriorCalculus.exteriorDerivative_isClosed C hC) x)

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem book_native_cech_differential_sub_at
    (f g : B→ℝ) (U : Set B) (hU : IsOpen U)
    (hf : ContMDiffOn IB IR ∞ f U) (hg : ContMDiffOn IB IR ∞ g U) (x : B) (hx : x∈U) :
    bookNativeCechDifferential (E:=E) (f-g) x=
      bookNativeCechDifferential (E:=E) f x-bookNativeCechDifferential (E:=E) g x := by
  have hSub : bookNativeCechZeroForm (E:=E) (f-g)=
      bookNativeCechZeroForm f-bookNativeCechZeroForm g := by
    funext p
    ext v
    rfl
  change Form.exteriorDerivative (bookNativeCechZeroForm (E:=E) (f-g)) x=_
  rw [hSub]
  exact book_native_cech_patch_exterior_sub _ _ U hU (book_native_cech_zeroForm_smoothOn U hU f hf)
    (book_native_cech_zeroForm_smoothOn U hU g hg) x hx

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem book_native_cech_differential_add_at
    (f g : B→ℝ) (U : Set B) (hU : IsOpen U)
    (hf : ContMDiffOn IB IR ∞ f U) (hg : ContMDiffOn IB IR ∞ g U) (x : B) (hx : x∈U) :
    bookNativeCechDifferential (E:=E) (f+g) x=
      bookNativeCechDifferential (E:=E) f x+bookNativeCechDifferential (E:=E) g x := by
  have h₀ := book_native_cech_differential_sub_at (E:=E) (f+g) g U hU (hf.add hg) hg x hx
  have he : f+g-g=f := add_sub_cancel_right f g
  rw [he] at h₀
  exact (eq_sub_iff_add_eq.mp h₀).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B] in
theorem book_native_cech_differential_congr_at
    (f g : B→ℝ) (U : Set B) (hU : IsOpen U) (h : EqOn f g U) (x : B) (hx : x∈U) :
    bookNativeCechDifferential (E:=E) f x=bookNativeCechDifferential (E:=E) g x :=
  book_native_cech_patch_exterior_congr_at _ _ U hU
    (fun y hy => congrArg (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IB y) (Fin 0)) (h hy)) x hx

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem book_native_cech_differential_of_local_constant
    (f : B→ℝ) (x : B) (hf : f =ᶠ[𝓝 x] fun _ => f x) :
    bookNativeCechDifferential (E:=E) f x=0 := by
  let g : B→ℝ := fun _ => f x
  have hEq : bookNativeFormView (bookNativeCechZeroForm (E:=E) f) =ᶠ[𝓝 x]
      bookNativeFormView (bookNativeCechZeroForm (E:=E) g) := by
    filter_upwards [hf] with y hy
    change f y=g y at hy
    exact congrArg (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IB y) (Fin 0)) hy
  have hDiff := (book_native_cech_exterior_eventuallyEq _ _ x hEq).self_of_nhds
  apply hDiff.trans
  apply book_native_cech_oneForm_ext_of_eval (bookNativeCechDifferential g) 0 x
  intro u
  rw [book_native_cech_differential_eval g x contMDiffAt_const,show (mfderiv IB IR g x : E→L[ℝ]ℝ)=0 from mfderiv_const]
  rfl

/-- Actual gluing of the equal local fields on an open cover.
The resulting total field is smooth and agrees near each
point with each of the valid original local fields. -/
theorem book_native_cech_glue_smooth_open_cover
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i)
    (A : ι→Form E B k) (hA : ∀ i,(A i).IsSmoothOn (U i))
    (h : ∀ i j,EqOn (bookNativeFormView (A i)) (bookNativeFormView (A j)) (U i∩U j)) :
    ∃ C : Form E B k,C.IsSmooth ∧ ∀ i,EqOn (bookNativeFormView C) (bookNativeFormView (A i)) (U i) := by
  classical
  let pick (p : B) := Classical.choose (hCov p)
  let C : Form E B k := fun p => A (pick p) p
  have hp (p : B) : p∈U (pick p) := Classical.choose_spec (hCov p)
  have hC (i : ι) : EqOn (bookNativeFormView C) (bookNativeFormView (A i)) (U i) := fun p hpi => h (pick p) i ⟨hp p,hpi⟩
  refine ⟨C,(book_native_cech_smoothOn_univ C).mp ?_,hC⟩
  apply book_native_cech_smoothOn_from_local_germs
  intro p _
  obtain ⟨F,hF,hEq⟩ := book_native_cech_patch_form_global_germ (U (pick p)) (hU (pick p))
    (A (pick p)) (hA (pick p)) p (hp p)
  exact ⟨F,hF,(Filter.eventuallyEq_of_mem ((hU (pick p)).mem_nhds (hp p)) (hC (pick p))).trans hEq⟩

#print axioms book_native_cech_form_sum_smoothOn
#print axioms book_native_cech_patch_exterior_congr_at
#print axioms book_native_cech_patch_exterior_sub
#print axioms book_native_cech_patch_exterior_exterior_zero
#print axioms book_native_cech_differential_sub_at
#print axioms book_native_cech_differential_add_at
#print axioms book_native_cech_differential_congr_at
#print axioms book_native_cech_differential_of_local_constant
#print axioms book_native_cech_glue_smooth_open_cover
end CannasHarness.Smooth.Ch30NativeChern

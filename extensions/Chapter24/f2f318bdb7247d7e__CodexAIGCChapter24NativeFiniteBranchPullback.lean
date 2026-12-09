import CannasHarness.CodexAIGCChapter24NativeDiskFormClosed
import Mathlib.Topology.Baire.Lemmas

/-! A smooth lift with pointwise finite ambiguity induces the same
two-form pullback as a smooth reference lift. Only the elementary
finite dense-open intersection theorem is used, not Baire space. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology ChartedSpace

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {X : Type*} [TopologicalSpace X] {J : Type*} [Finite J]

/-- A finite closed cover has a dense union of interiors, without
any Baire assumption on the space. -/
theorem nativeDense_iUnion_interior_of_finiteClosedCover
    (T : J → Set X) (hc : ∀ j, IsClosed (T j)) (hcov : ∀ x : X, ∃ j, x ∈ T j) :
    Dense (⋃ j, interior (T j)) := by
  let B : J → Set X := fun j ↦ (frontier (T j))ᶜ
  have hd : Dense (⋂ j, B j) := by
    rw [← sInter_range]
    apply (toFinite (range B)).dense_sInter
    · rintro _ ⟨j,rfl⟩
      exact isClosed_frontier.isOpen_compl
    · rintro _ ⟨j,rfl⟩
      exact interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc j))
  refine hd.mono ?_
  intro x hx
  obtain ⟨j,hj⟩ := hcov x
  refine mem_iUnion.mpr ⟨j,?_⟩
  by_contra hn
  exact (mem_iInter.mp hx j) ((mem_frontier_iff_notMem_interior hj).mpr hn)

open CannasHarness.Smooth

variable {A B : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Smoothness of an ordinary two-form pulled back by a smooth map
between the open Euclidean model domains. -/
theorem nativeModelForm_pullback_contDiffOn
    (b : Form B B 2) (f : A → B) (U : Set A) (V : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (hb : ContDiffOn ℝ (F := B [⋀^Fin 2]→L[ℝ] ℝ) ∞ b V)
    (hf : ContDiffOn ℝ ∞ f U) (hUV : MapsTo f U V) :
    ContDiffOn ℝ ∞ (nativeEuclideanPullback f b) U := by
  intro x hx
  have hf' := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hb' := (hb (f x) (hUV hx)).contDiffAt (hV.mem_nhds (hUV hx))
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf'.fderiv_right (by simp)
  have h := nativeAlt₂_comp_contDiffAt (hb'.comp x hf') hd
  have e : nativeEuclideanPullback f b =
      fun y ↦ (b (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
    funext y
    simp only [nativeEuclideanPullback,Form.pullback,mfderiv_eq_fderiv]
    rfl
  rw [e]
  exact h.contDiffWithinAt

omit [FiniteDimensional ℝ A] in
/-- Equality of the actual pullbacks follows from germ equality of
the parametrizations, even if they differ off the open domain. -/
theorem nativeModelForm_pullback_eq_of_eventuallyEq
    (b : Form B B 2) {f g : A → B} {x : A} (h : f =ᶠ[𝓝 x] g) :
    Form.pullback (E := A) f b x = Form.pullback (E := A) g b x := by
  simp only [Form.pullback,mfderiv_eq_fderiv,h.fderiv_eq]
  let β : B → B [⋀^Fin 2]→L[ℝ] ℝ := b
  exact congrArg (fun z : B ↦ (β z).compContinuousLinearMap (fderiv ℝ g x)) h.eq_of_nhds

/-- Comparing any two smooth model maps related pointwise by one of
finitely many linear symmetries of a given form requires no choice of
a continuous branch. Their genuine pullbacks are equal everywhere. -/
theorem nativeModelForm_pullback_eq_of_finite_branches
    (b : Form B B 2) (f g : A → B) (L : J → B →L[ℝ] B)
    (U : Set A) (V : Set B) (hU : IsOpen U) (hV : IsOpen V)
    (hb : ContDiffOn ℝ (F := B [⋀^Fin 2]→L[ℝ] ℝ) ∞ b V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hfV : MapsTo f U V) (hgV : MapsTo g U V)
    (hL : ∀ j : J, ∀ y ∈ V, Form.pullback (E := B) (L j) b y = b y)
    (hbr : ∀ x ∈ U, ∃ j, f x = L j (g x)) :
    EqOn (nativeEuclideanPullback f b)
      (nativeEuclideanPullback g b) U := by
  let T : J → Set U := fun j ↦ {x | f x.val = L j (g x.val)}
  have hT : ∀ j, IsClosed (T j) := by
    intro j
    exact isClosed_eq hf.continuousOn.restrict ((L j).continuous.comp hg.continuousOn.restrict)
  have hd : Dense (⋃ j, interior (T j)) :=
    nativeDense_iUnion_interior_of_finiteClosedCover T hT (fun x ↦ hbr x.val x.property)
  let pf : U → A [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ Form.pullback (E := A) f b x.val
  let pg : U → A [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ Form.pullback (E := A) g b x.val
  have hEq : IsClosed {x : U | pf x = pg x} :=
    isClosed_eq (nativeModelForm_pullback_contDiffOn b f U V hU hV hb hf hfV).continuousOn.restrict
      (nativeModelForm_pullback_contDiffOn b g U V hU hV hb hg hgV).continuousOn.restrict
  have hSome : (⋃ j, interior (T j)) ⊆ {x : U | pf x = pg x} := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    let e : U → A := Subtype.val
    have hn : (e '' interior (T j)) ∈ 𝓝 x.val :=
      (hU.isOpenMap_subtype_val _ isOpen_interior).mem_nhds ⟨x,hj,rfl⟩
    have he : f =ᶠ[𝓝 x.val] (L j : B → B) ∘ g := by
      filter_upwards [hn] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      change z ∈ T j
      exact interior_subset hz
    have hgd := ((hg x.val x.property).contDiffAt
      (hU.mem_nhds x.property)).differentiableAt (by simp)
    change Form.pullback (E := A) f b x.val = Form.pullback (E := A) g b x.val
    rw [nativeModelForm_pullback_eq_of_eventuallyEq b he,
      nativeForm_pullback_comp_at g (L j) b x.val hgd.mdifferentiableAt
        (L j).differentiableAt.mdifferentiableAt]
    have happ : (Form.pullback (E := B) (L j) b) (g x.val) = b (g x.val) :=
      hL j (g x.val) (hgV x.property)
    let comp : (B [⋀^Fin 2]→L[ℝ] ℝ) → A [⋀^Fin 2]→L[ℝ] ℝ :=
      fun α ↦ α.compContinuousLinearMap (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) g x.val)
    exact congrArg comp happ
  have hall : closure (⋃ j, interior (T j)) ⊆ {x : U | pf x = pg x} := closure_minimal hSome hEq
  intro x hx
  exact hall (hd ⟨x,hx⟩)

end CannasHarness.Smooth.Ch24FiniteSlice

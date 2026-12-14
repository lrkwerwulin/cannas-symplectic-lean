import CannasHarness.Chapter30ActualPhysicalOrbitBandFibres
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! The projection is the class map of the actual underlying orbit
quotient, with the quotient topology left unchanged. Smooth atlases
and local principal sections are explicit inputs on individual levels.
No atlas is supplied or concluded on a total quotient of a band. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

/-- The degree-two tensor component of a native form, evaluated on
the chart-model representation of the actual tangent fibre. No
continuity/smoothness as a field is built into this type. -/
abbrev BookNativeTwoForm (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  X → (E [⋀^Fin 2]→L[ℝ] ℝ)

section Pullback
variable {E F H X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace H Z]

/-- Actual native pullback using the differential of the given map;
this is the degree-two tensor of the usual differential-form pullback. -/
def bookNativeTwoPullback (f : X → Y) (β : BookNativeTwoForm F Y) :
    BookNativeTwoForm E X :=
  fun x => (β (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)

theorem book_native_two_pullback_comp (f : X → Y) (g : Y → Z)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,H) g) (β : BookNativeTwoForm H Z) :
    bookNativeTwoPullback (E:=E) (F:=H) (g ∘ f) β =
      bookNativeTwoPullback (E:=E) (F:=F) f (bookNativeTwoPullback (E:=F) (F:=H) g β) := by
  funext x
  ext u
  rw [bookNativeTwoPullback, bookNativeTwoPullback, bookNativeTwoPullback,
    mfderiv_comp x (hg (f x)) (hf x)]
  rfl

theorem book_native_two_pullback_affine {ι : Type*} [Fintype ι] (f : X → Y)
    (Ω : BookNativeTwoForm F Y) (β : ι → BookNativeTwoForm F Y) (t : ι → ℝ) :
    bookNativeTwoPullback (E:=E) (F:=F) f (Ω - ∑ i, t i • β i) =
      bookNativeTwoPullback (E:=E) (F:=F) f Ω - ∑ i, t i • bookNativeTwoPullback (E:=E) (F:=F) f (β i) := by
  funext x
  ext v
  simp [bookNativeTwoPullback,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

end Pullback

section Projection
variable (G : Type*) [Group G] {E F X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace F (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,F)

/-- Data read from a compatible native principal quotient atlas on
this exact fixed level, not an independently chosen projection. -/
structure BookFixedOrbitProjection where
  smoothClass : ContMDiff IX IQ ∞ p
  localSection : ∀ q : Q, ∃ V : Opens Q, q ∈ V ∧
    ∃ s : V → X, ContMDiff IQ IX ∞ s ∧ ∀ y : V, p (s y) = y.val

variable {G} (A : BookFixedOrbitProjection (E:=E) (F:=F) G (X:=X))
include A

/-- Use the actual smooth section on its open chart and any extension
away from it; the resulting smooth section *germ* is independent of
how we make that extension. -/
theorem book_actual_fixed_orbit_local_section_at (q : Q) :
    ∃ s : Q → X, ContMDiffAt IQ IX ∞ s q ∧ (p ∘ s) =ᶠ[𝓝 q] id := by
  classical
  obtain ⟨V,hV,s,hs,hps⟩ := A.localSection q
  let qV : V := ⟨q,hV⟩
  let S : Q → X := fun y => if hy : y ∈ V then s ⟨y,hy⟩ else s qV
  have hS : (fun y : V => S y.val) = s := by
    funext y
    simp [S,y.property]
  refine ⟨S,?_ ,?_⟩
  · have hs' : ContMDiffAt IQ IX ∞ (fun y : V => S y.val) qV := by
      rw [hS]
      exact hs qV
    exact contMDiffAt_subtype_iff.mp hs'
  · filter_upwards [V.2.mem_nhds hV] with y hy
    change p (S y) = y
    have hSy : S y = s ⟨y,hy⟩ := dif_pos hy
    rw [hSy]
    exact hps ⟨y,hy⟩

/-- A genuine native local right split at a section representative,
sufficient to read every tensor of the fixed-level quotient. -/
theorem book_actual_fixed_orbit_projection_right_split (q : Q) :
    ∃ x : X, p x = q ∧ ∃ R : F →L[ℝ] E,
      (mfderiv IX IQ p x).comp R = ContinuousLinearMap.id ℝ F := by
  obtain ⟨s,hs,hps⟩ := book_actual_fixed_orbit_local_section_at A q
  have hJ : (p ∘ s) q = id q := hps.eq_of_nhds
  refine ⟨s q,hJ,mfderiv IQ IX s q,?_⟩
  have hComp := mfderiv_comp (I:=IQ) (I':=IX) (I'':=IQ) q
    (A.smoothClass.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  exact hComp.symm.trans ((hps.mfderiv_eq (I:=IQ) (I':=IQ)).trans mfderiv_id)

/-- Smoothness descends to the actual quotient from its projection,
using only local sections of this individual level. -/
theorem book_actual_smooth_of_fixed_orbit_projection_comp {H Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace Y] [ChartedSpace H Y]
    (g : Q → Y) (hg : ContMDiff IX 𝓘(ℝ,H) ∞ (g ∘ p)) :
    ContMDiff IQ 𝓘(ℝ,H) ∞ g := by
  intro q
  obtain ⟨s,hs,hps⟩ := book_actual_fixed_orbit_local_section_at A q
  apply ContMDiffAt.congr_of_eventuallyEq ((hg (s q)).comp q hs)
  filter_upwards [hps] with y hy
  exact congrArg g hy.symm

/-- A tensor equality may be tested by pullback to the original
entire fixed level; the proof evaluates lifts of arbitrary tangent
vectors, not just chosen horizontal vectors. -/
theorem book_actual_fixed_orbit_two_pullback_injective :
    Injective (bookNativeTwoPullback (E:=E) (F:=F) p : BookNativeTwoForm F Q → BookNativeTwoForm E X) := by
  intro Ω η h
  funext q
  ext u
  obtain ⟨x,hx,R,hR⟩ := book_actual_fixed_orbit_projection_right_split A q
  have hV : (fun j => mfderiv IX IQ p x (R (u j))) = u := by
    funext j
    exact congrArg (fun L : F →L[ℝ] F => L (u j)) hR
  have hX := congrArg (fun α : BookNativeTwoForm E X => α x (R ∘ u)) h
  change (Ω (p x)) (fun j => mfderiv IX IQ p x (R (u j))) =
    (η (p x)) (fun j => mfderiv IX IQ p x (R (u j))) at hX
  rw [hV,hx] at hX
  exact hX

end Projection

section Comparison
variable {G E₀ E₁ F₀ F₁ X₀ X₁ : Type*} [Group G]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace X₀] [ChartedSpace E₀ X₀] [MulAction G X₀]
  [TopologicalSpace X₁] [ChartedSpace E₁ X₁] [MulAction G X₁]
  [ChartedSpace F₀ (BookBandOrbitQuotient G X₀)]
  [ChartedSpace F₁ (BookBandOrbitQuotient G X₁)]
local notation "Q₀" => (BookBandOrbitQuotient G X₀)
local notation "Q₁" => (BookBandOrbitQuotient G X₁)
local notation "p₀" => (bookBandOrbitClass G : X₀ → Q₀)
local notation "p₁" => (bookBandOrbitClass G : X₁ → Q₁)
variable (A₀ : BookFixedOrbitProjection (E:=E₀) (F:=F₀) G (X:=X₀))
  (A₁ : BookFixedOrbitProjection (E:=E₁) (F:=F₁) G (X:=X₁))
  (e : X₀ ≃ₜ X₁) (he : ∀ (g : G) x, e (g • x) = g • e x)
  (h₀ : ContMDiff 𝓘(ℝ,E₀) 𝓘(ℝ,E₁) ∞ e)
  (h₁ : ContMDiff 𝓘(ℝ,E₁) 𝓘(ℝ,E₀) ∞ e.symm)

include A₀ A₁ h₀ h₁ in
/-- The very same fixed-level orbit homeomorphism, with both native
maps proved smooth using the supplied individual principal atlases. -/
def bookActualFixedOrbitDiffeomorph : Diffeomorph 𝓘(ℝ,F₀) 𝓘(ℝ,F₁) Q₀ Q₁ ∞ := by
  let d := bookOrbitHomeoOfEquivariant e he
  refine ⟨d.toEquiv, ?_, ?_⟩
  · apply book_actual_smooth_of_fixed_orbit_projection_comp A₀ (d : Q₀ → Q₁)
    change ContMDiff 𝓘(ℝ,E₀) 𝓘(ℝ,F₁) ∞ (p₁ ∘ e)
    exact A₁.smoothClass.comp h₀
  · apply book_actual_smooth_of_fixed_orbit_projection_comp A₁ (d.symm : Q₁ → Q₀)
    change ContMDiff 𝓘(ℝ,E₁) 𝓘(ℝ,F₀) ∞ (p₀ ∘ e.symm)
    exact A₀.smoothClass.comp h₁

theorem book_actual_fixed_orbit_diffeomorph_class (x : X₀) :
    bookActualFixedOrbitDiffeomorph A₀ A₁ e he h₀ h₁ (p₀ x) = p₁ (e x) := rfl

theorem book_actual_fixed_orbit_diffeomorph_inverse_class (y : X₁) :
    (bookActualFixedOrbitDiffeomorph A₀ A₁ e he h₀ h₁).symm (p₁ y) = p₀ (e.symm y) := rfl

end Comparison
end Cannas.ActualBookNearbyFree

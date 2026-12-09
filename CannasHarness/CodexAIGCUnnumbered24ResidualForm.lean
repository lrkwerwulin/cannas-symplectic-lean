import CannasHarness.CodexAIGCReduction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! §24.3: descent of preservation of the reduced form, assuming the
smooth descended map and the reduction pullback identity. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E F H M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace H P]

/-- Functoriality of the project's actual tangent pullback. -/
theorem ch24_formPullback_comp {k : ℕ} {f : M → N} {g : N → P}
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,H) g) (w : Form H P k) :
    Form.pullback (E := E) (g ∘ f) w =
      Form.pullback (E := E) (F := F) f (Form.pullback (E := F) g w) := by
  funext x
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  let B : F →L[ℝ] H := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H) g (f x)
  let W : H [⋀^Fin k]→L[ℝ] ℝ := w (g (f x))
  have hD : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (g ∘ f) x : E →L[ℝ] H) = B.comp A :=
    mfderiv_comp x (hg (f x)) (hf x)
  change W.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (g ∘ f) x) =
    (W.compContinuousLinearMap B).compContinuousLinearMap A
  exact (congrArg W.compContinuousLinearMap hD).trans (by ext v; rfl)

/-- Surjectivity of the map and its tangent maps implies injectivity of
pullback of actual manifold forms. -/
theorem ch24_formPullback_injective_of_lifts {k : ℕ} {f : M → N}
    (hlifts : ∀ y, ∃ x, f x = y ∧ Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    Function.Injective (Form.pullback f : Form F N k → Form E M k) := by
  intro α β h
  funext y
  obtain ⟨x, rfl, hd⟩ := hlifts y
  apply ContinuousAlternatingMap.ext
  intro v
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  have hv : ∀ i, ∃ z : E, L z = v i := fun i => hd (v i)
  choose u hu using hv
  have hvec : (⇑L ∘ u) = v := funext hu
  let A : F [⋀^Fin k]→L[ℝ] ℝ := α (f x)
  let B : F [⋀^Fin k]→L[ℝ] ℝ := β (f x)
  have hw := congrArg (fun T : Form E M k => T x u) h
  change A (⇑L ∘ u) = B (⇑L ∘ u) at hw
  exact (congrArg A hvec).symm.trans (hw.trans (congrArg B hvec))

/-- In particular, a surjective map with surjective tangent maps has
injective pullback in every degree. -/
theorem ch24_formPullback_injective {k : ℕ} {f : M → N}
    (hs : Function.Surjective f)
    (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    Function.Injective (Form.pullback f : Form F N k → Form E M k) :=
  ch24_formPullback_injective_of_lifts (fun y => by
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, hx, hd x⟩)

/-- If level-set form preservation descends through a smooth surjective
submersion, then it is preservation of the actual reduced symplectic form. -/
theorem ch24_descendedMap_preserves_reducedForm_of_lifts
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N]
    {π : M → N} {f : M → M} {g : N → N}
    (hπ : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) π)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,F) g)
    (hlifts : ∀ y, ∃ x, π x = y ∧ Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π x))
    (ωred : SymplecticForm F N) (ωlevel : Form E M 2)
    (hred : Form.pullback π ωred.form = ωlevel)
    (hcomm : g ∘ π = π ∘ f)
    (hlevel : Form.pullback f ωlevel = ωlevel) :
    Form.pullback g ωred.form = ωred.form := by
  apply ch24_formPullback_injective_of_lifts hlifts
  calc
    Form.pullback π (Form.pullback g ωred.form) =
      Form.pullback (g ∘ π) ωred.form := (ch24_formPullback_comp hπ hg _).symm
    _ = Form.pullback (π ∘ f) ωred.form := congrArg (fun ψ : M → N => Form.pullback (E := E) ψ ωred.form) hcomm
    _ = Form.pullback f (Form.pullback π ωred.form) := ch24_formPullback_comp hf hπ _
    _ = Form.pullback π ωred.form := by rw [hred, hlevel]


/-- Surjective submersion specialization of the reduced-form descent. -/
theorem ch24_descendedMap_preserves_reducedForm
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N]
    {π : M → N} {f : M → M} {g : N → N}
    (hπ : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) π)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,F) g)
    (hs : Function.Surjective π)
    (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π x))
    (ωred : SymplecticForm F N) (ωlevel : Form E M 2)
    (hred : Form.pullback π ωred.form = ωlevel)
    (hcomm : g ∘ π = π ∘ f)
    (hlevel : Form.pullback f ωlevel = ωlevel) :
    Form.pullback g ωred.form = ωred.form :=
  ch24_descendedMap_preserves_reducedForm_of_lifts hπ hf hg
    (fun y => by
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, hx, hd x⟩) ωred ωlevel hred hcomm hlevel

/-- A differentiable local section through a lift splits the tangent map
at that lift. The right inverse need only hold near the base point. -/
theorem ch24_surjective_mfderiv_of_localSection
    {π : M → N} {s : N → M} {y : N}
    (hπ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y))
    (hs : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) s y)
    (hsec : (π ∘ s) =ᶠ[nhds y] id) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y)) := by
  have hh := hsec.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))
  have hC : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y) : E →L[ℝ] F).comp
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y) = ContinuousLinearMap.id ℝ F :=
    (mfderiv_comp y hπ hs).symm.trans (hh.trans mfderiv_id)
  intro v
  refine ⟨mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y (show F from v), ?_⟩
  exact congrArg (fun L : F →L[ℝ] F => L (show F from v)) hC

/-- Each point of the quotient can instead supply just one differentiable
local section; no all-fibers tangent-surjectivity hypothesis is needed. -/
theorem ch24_descendedMap_preserves_reducedForm_of_localSections
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N]
    {π : M → N} {f : M → M} {g : N → N}
    (hπ : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) π)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) f)
    (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,F) g)
    (hsects : ∀ y : N, ∃ s : N → M, MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) s y ∧
      (π ∘ s) =ᶠ[nhds y] id)
    (ωred : SymplecticForm F N) (ωlevel : Form E M 2)
    (hred : Form.pullback π ωred.form = ωlevel)
    (hcomm : g ∘ π = π ∘ f)
    (hlevel : Form.pullback f ωlevel = ωlevel) :
    Form.pullback g ωred.form = ωred.form :=
  ch24_descendedMap_preserves_reducedForm_of_lifts hπ hf hg
    (fun y => by
      obtain ⟨s, hs, he⟩ := hsects y
      exact ⟨s y, he.eq_of_nhds, ch24_surjective_mfderiv_of_localSection (hπ (s y)) hs he⟩)
    ωred ωlevel hred hcomm hlevel

#print axioms ch24_formPullback_comp
#print axioms ch24_formPullback_injective
#print axioms ch24_descendedMap_preserves_reducedForm
#print axioms ch24_surjective_mfderiv_of_localSection
#print axioms ch24_descendedMap_preserves_reducedForm_of_localSections

end CannasHarness.Smooth

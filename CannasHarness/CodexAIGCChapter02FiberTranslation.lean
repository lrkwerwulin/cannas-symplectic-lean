import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality
import CannasHarness.CodexAIGCUnnumbered03

/-! # §2.4: nonzero cotangent fiber translations are not cotangent lifts -/
set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch02Cotangent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "T" => CotangentBundle E M
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,CotangentModel E)

private def fiberCovector (p : T) : E →L[ℝ] ℝ := p.snd

/-- Translation along the literal fiber of the bundled cotangent projection. -/
def fiberTranslation (η : Form E M 1) (p : T) : T :=
  ⟨p.proj, fiberCovector p + fiberCovector (cotangentSection η p.proj)⟩

theorem fiberTranslation_not_cotangentLift (η : Form E M 1)
    (hne : ∃ x : M, fiberCovector (cotangentSection η x) ≠ 0)
    (f : M ≃ₘ⟮I,I⟯ M) : fiberTranslation η ≠ cotangentLift f := by
  obtain ⟨x, hx⟩ := hne
  intro he
  have h := congrFun he (⟨x, 0⟩ : T)
  have hc := congrArg (fiberCovector (E := E) (M := M)) h
  apply hx
  change (0 : E →L[ℝ] ℝ) + fiberCovector (cotangentSection η x) = 0 at hc
  rwa [zero_add] at hc

/-- Reversing the translating section gives the exact inverse. -/
def fiberTranslationEquiv (η : Form E M 1) : T ≃ T where
  toFun := fiberTranslation η
  invFun p := ⟨p.proj, fiberCovector p - fiberCovector (cotangentSection η p.proj)⟩
  left_inv := by
    rintro ⟨x, p⟩
    let q : E →L[ℝ] ℝ := p
    have h : q + fiberCovector (cotangentSection η x) - fiberCovector (cotangentSection η x) = q :=
      add_sub_cancel_right q _
    exact congrArg (fun c : E →L[ℝ] ℝ => (⟨x,c⟩ : T)) h
  right_inv := by
    rintro ⟨x, p⟩
    let q : E →L[ℝ] ℝ := p
    have h : q - fiberCovector (cotangentSection η x) + fiberCovector (cotangentSection η x) = q :=
      sub_add_cancel q _
    exact congrArg (fun c : E →L[ℝ] ℝ => (⟨x,c⟩ : T)) h

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- For a smooth closed one-form, its actual fiber translation gives a
diffeomorphism preserving the actual canonical two-form. The statement is
applied to a nonzero section to witness non-surjectivity. -/
def fiberTranslationCanonicalStatement (η : Form E M 1) : Prop :=
  Form.IsSmooth η → Form.IsClosed η →
    ∃ F : T ≃ₘ⟮IT,IT⟯ T, (F : T → T) = fiberTranslation η ∧
      Form.pullback F (canonicalCotangentForm (E := E) (M := M)) =
        canonicalCotangentForm (E := E) (M := M)

/-- The cotangent-lift assignment misses a canonical symplectomorphism
whenever there is a smooth closed section nonzero at at least one point. -/
def cotangentLiftNonSurjectivityStatement : Prop :=
  (∃ η : Form E M 1, Form.IsSmooth η ∧ Form.IsClosed η ∧
    ∃ x : M, fiberCovector (cotangentSection η x) ≠ 0) →
    ∃ F : T ≃ₘ⟮IT,IT⟯ T,
      Form.pullback F (canonicalCotangentForm (E := E) (M := M)) =
        canonicalCotangentForm (E := E) (M := M) ∧
      ∀ f : M ≃ₘ⟮I,I⟯ M, (F : T → T) ≠ cotangentLift f

omit [FiniteDimensional ℝ E] in
theorem cotangentLiftNonSurjectivity_of_translation
    (h : ∀ η : Form E M 1, fiberTranslationCanonicalStatement η) :
    cotangentLiftNonSurjectivityStatement (E := E) (M := M) := by
  rintro ⟨η, hs, hc, hn⟩
  obtain ⟨F, hF, hω⟩ := h η hs hc
  exact ⟨F, hω, fun f => hF ▸ fiberTranslation_not_cotangentLift η hn f⟩

#print axioms fiberTranslationEquiv
#print axioms fiberTranslation_not_cotangentLift
#print axioms fiberTranslationCanonicalStatement
#print axioms cotangentLiftNonSurjectivityStatement
#print axioms cotangentLiftNonSurjectivity_of_translation

end CannasHarness.Smooth.Ch02Cotangent

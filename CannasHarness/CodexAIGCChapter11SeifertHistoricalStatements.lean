import CannasHarness.CodexAIGCChapter11PeriodicReeb

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11Seifert

abbrev Model3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere3 := Ch11Sphere3
abbrev Field := (p : Sphere3) → TangentSpace 𝓘(ℝ,Model3) p

/-- Regularity of the actual tangent-bundle section, not merely of its base map. -/
def HasFieldRegularity (n : ℕ∞ω) (X : Field) : Prop :=
  ContMDiff 𝓘(ℝ,Model3) (𝓘(ℝ,Model3).tangent) n
    (fun p => (⟨p,X p⟩ : TangentBundle 𝓘(ℝ,Model3) Sphere3))

/-- Actual global nonconstant periodic solution of the autonomous field. -/
def HasNonconstantPeriodicIntegralCurve (X : Field) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Sphere3,
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Model3) 1 γ ∧ Function.Periodic γ T ∧
    (∃ s t, γ s ≠ γ t) ∧
    ∀ t, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model3) γ t (1 : ℝ) = X (γ t)

def IsSeifertCounterexample (n : ℕ∞ω) (X : Field) : Prop :=
  HasFieldRegularity n X ∧ (∀ p, X p ≠ 0) ∧ ¬ HasNonconstantPeriodicIntegralCurve X

/-- Schweitzer's historical existence result as reported in §11.3 (statement only). -/
def schweitzerC1CounterexampleStatement : Prop :=
  ∃ X : Field, IsSeifertCounterexample 1 X

/-- Kristina Kuperberg's historical existence result in §11.3 (statement only). -/
def kuperbergSmoothCounterexampleStatement : Prop :=
  ∃ X : Field, IsSeifertCounterexample ∞ X

/-- Literal global C¹ integral flow, preserving a smooth nowhere-zero
three-form by its actual native pullback. The group law enforces invertible
time maps; this is not a condition on an arbitrary scalar or measure stand-in. -/
def HasSmoothVolumePreservingC1Flow (X : Field) : Prop :=
  ∃ (ν : Form Model3 Sphere3 3) (Φ : ℝ → Sphere3 → Sphere3),
    ν.IsSmooth ∧ (∀ p, ν p ≠ 0) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model3)) 𝓘(ℝ,Model3) 1
      (fun tp : ℝ × Sphere3 => Φ tp.1 tp.2) ∧
    (∀ p, Φ 0 p = p) ∧
    (∀ s t p, Φ (s+t) p = Φ s (Φ t p)) ∧
    (∀ t p, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model3) (fun r => Φ r p) t (1 : ℝ) = X (Φ t p)) ∧
    ∀ t, Form.pullback (Φ t) ν = ν

/-- Greg Kuperberg's historical volume-preserving C¹ existence result in §11.3.
No claim about present-day status of the smooth volume-preserving case. -/
def kuperbergVolumeC1CounterexampleStatement : Prop :=
  ∃ X : Field, IsSeifertCounterexample 1 X ∧ HasSmoothVolumePreservingC1Flow X

#print axioms schweitzerC1CounterexampleStatement
#print axioms kuperbergSmoothCounterexampleStatement
#print axioms kuperbergVolumeC1CounterexampleStatement
end CannasHarness.Smooth.Ch11Seifert


import CannasHarness.CodexAIGCUnnumbered15
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000

/-! §15.2, printed p.88 (physical p.96). Concrete degree-zero
pieces for the Dolbeault comparison. Global sections are literal
holomorphic functions, and degree-zero sheaf cohomology is evaluated
at the terminal open. The actual comparison of the global Dolbeault
cocycles with holomorphic functions is separate. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open CategoryTheory CategoryTheory.Abelian TopologicalSpace Opposite

namespace CannasHarness.Smooth

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (HolomorphicChartModel n) X]
  [IsManifold 𝓘(ℂ, HolomorphicChartModel n) ∞ X]

/-- Extend the literal global section by identifying the terminal open with X.
The germwise holomorphic condition implies actual manifold smoothness over ℂ. -/
theorem terminalHolomorphicSection_contMDiff
    (f : holomorphicZeroFormSections (n := n) (⊤ : Opens X)) :
    ContMDiff 𝓘(ℂ, HolomorphicChartModel n) 𝓘(ℂ, ℂ) ∞
      (fun x : X => f.val ⟨x, trivial⟩) := by
  intro p
  let P := holomorphicZeroFormPrelocal (n := n) (X := X)
  have hf : P.sheafify.pred f.val := f.property
  obtain ⟨V, hp, i, hV⟩ := hf ⟨p, trivial⟩
  obtain ⟨g, hg, heq⟩ := hV
  have hG : ContMDiffOn 𝓘(ℂ, HolomorphicChartModel n) 𝓘(ℂ, ℂ) ∞
      (fun x : X => f.val ⟨x, trivial⟩) V :=
    hg.congr (fun q hq => heq ⟨q, hq⟩)
  exact hG.contMDiffAt (V.isOpen.mem_nhds hp)

/-- Literal terminal-open sections and global holomorphic functions
are identified by restriction/extension, complex linearly. -/
def terminalHolomorphicSectionEquiv :
    holomorphicZeroFormSections (n := n) (⊤ : Opens X) ≃ₗ[ℂ]
      globalHolomorphicFunctions (n := n) (X := X) where
  toFun f := ⟨fun x => f.val ⟨x, trivial⟩, terminalHolomorphicSection_contMDiff f⟩
  invFun g := ⟨fun x => g.val x,
    (holomorphicZeroFormPrelocal (n := n) (X := X)).sheafifyOf
      ⟨g.val, (show ContMDiff 𝓘(ℂ, HolomorphicChartModel n) 𝓘(ℂ, ℂ) ∞ g.val
        from g.property).contMDiffOn, fun _ => rfl⟩⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Genuine H⁰ of the actual holomorphic function sheaf, evaluated on X.
Mathlib supplies additive sheaf cohomology here, not a complex-linear
structure on the Ext group. -/
def holomorphicZeroFormSheafHZeroEquiv
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))] :
    holomorphicZeroFormSheafCohomology (n := n) (X := X) (hExt := hExt) 0 ≃+
      globalHolomorphicFunctions (n := n) (X := X) := by
  let F := holomorphicZeroFormSheaf (n := n) (X := X)
  let e := @CategoryTheory.Sheaf.H.equiv₀ (Opens X) _ (Opens.grothendieckTopology X)
    (by infer_instance) hExt F (⊤ : Opens X) CategoryTheory.Limits.isTerminalTop
  exact e.trans (terminalHolomorphicSectionEquiv (n := n) (X := X)).toAddEquiv

#print axioms terminalHolomorphicSection_contMDiff
#print axioms terminalHolomorphicSectionEquiv
#print axioms holomorphicZeroFormSheafHZeroEquiv

end CannasHarness.Smooth

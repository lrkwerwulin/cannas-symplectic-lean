import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Internal graph-calculus lemma for the original §4.1 recipe.
All derivatives are the native derivatives of actual smooth maps.
No symplectic or image-submanifold conclusion is counted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch04NativeProjectedGraph

universe u

variable {U V W HU HV HW N X Y : Type u}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace HU] [TopologicalSpace HV] [TopologicalSpace HW]
  [TopologicalSpace N] [ChartedSpace HU N]
  [TopologicalSpace X] [ChartedSpace HV X]
  [TopologicalSpace Y] [ChartedSpace HW Y]
  {JN : ModelWithCorners ℝ U HU}
  {JX : ModelWithCorners ℝ V HV}
  {JY : ModelWithCorners ℝ W HW}

def projectionGraphMap
    (first : Diffeomorph JN JX N X ∞) (second : Diffeomorph JN JY N Y ∞) :
    Diffeomorph JX JY X Y ∞ :=
  Diffeomorph.trans (Diffeomorph.symm first) second

theorem projectionGraphMap_formula (γ : N → X × Y)
    (first : Diffeomorph JN JX N X ∞) (second : Diffeomorph JN JY N Y ∞)
    (h₁ : ∀ z, first z = (γ z).1) (h₂ : ∀ z, second z = (γ z).2) (p : X) :
    γ (first.symm p) = (p,projectionGraphMap first second p) := by
  exact Prod.ext ((h₁ (first.symm p)).symm.trans (first.apply_symm_apply p))
    (h₂ (first.symm p)).symm

theorem projectionGraphMap_range (γ : N → X × Y)
    (first : Diffeomorph JN JX N X ∞) (second : Diffeomorph JN JY N Y ∞)
    (h₁ : ∀ z, first z = (γ z).1) (h₂ : ∀ z, second z = (γ z).2) :
    Set.range (fun p : X => (p,projectionGraphMap first second p)) = Set.range γ := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨first.symm p,projectionGraphMap_formula γ first second h₁ h₂ p⟩
  · rintro ⟨z,rfl⟩
    refine ⟨first z,?_⟩
    exact (projectionGraphMap_formula γ first second h₁ h₂ (first z)).symm.trans
      (congrArg γ (first.symm_apply_apply z))

theorem projectionGraphMap_native_jet (γ : N → X × Y)
    (first : Diffeomorph JN JX N X ∞) (second : Diffeomorph JN JY N Y ∞)
    (h₁ : ∀ z, first z = (γ z).1) (h₂ : ∀ z, second z = (γ z).2)
    (hγ : ContMDiff JN (ModelWithCorners.prod JX JY) ∞ γ)
    (p : X) (v : TangentSpace JX p) :
    mfderiv JN (ModelWithCorners.prod JX JY) γ (first.symm p)
      (mfderiv JX JN first.symm p v) =
      (v,mfderiv JX JY (projectionGraphMap first second) p v) := by
  let φ : Diffeomorph JX JY X Y ∞ := projectionGraphMap first second
  let L : Diffeomorph JX JN X N ∞ := first.symm
  have he : γ ∘ L = fun q : X => (q,φ q) := funext (projectionGraphMap_formula γ first second h₁ h₂)
  have hc : (mfderiv JN (ModelWithCorners.prod JX JY) γ (L p)).comp (mfderiv JX JN L p) =
      mfderiv JX (ModelWithCorners.prod JX JY) (γ ∘ L) p :=
    (mfderiv_comp p ((hγ (L p)).mdifferentiableAt (by simp))
      ((L.contMDiff p).mdifferentiableAt (by simp))).symm
  have hId : MDifferentiableAt JX JX (id : X → X) p := mdifferentiableAt_id
  have hφ : MDifferentiableAt JX JY (φ : X → Y) p := (φ.contMDiff p).mdifferentiableAt (by simp)
  have hPair :
      mfderiv JX (ModelWithCorners.prod JX JY) (fun q : X => (q,φ q)) p v =
        (mfderiv JX JX (id : X → X) p v,mfderiv JX JY φ p v) :=
    congrArg (fun P : V →L[ℝ] (V × W) => P v) (mfderiv_prodMk hId hφ)
  have hX : mfderiv JX JX (id : X → X) p v = v :=
    congrArg (fun P : V →L[ℝ] V => P v) (mfderiv_id (I := JX) (x := p))
  have hD : (mfderiv JX (ModelWithCorners.prod JX JY) (γ ∘ L) p : V →L[ℝ] (V × W)) =
      mfderiv JX (ModelWithCorners.prod JX JY) (fun q : X => (q,φ q)) p :=
    mfderiv_congr (I := JX) (I' := ModelWithCorners.prod JX JY) (x := p) he
  exact (congrArg (fun P : V →L[ℝ] (V × W) => P v) (hc.trans hD)).trans
    (hPair.trans (Prod.ext hX rfl))

#print axioms projectionGraphMap_formula
#print axioms projectionGraphMap_range
#print axioms projectionGraphMap_native_jet
end CannasHarness.Smooth.Ch04NativeProjectedGraph

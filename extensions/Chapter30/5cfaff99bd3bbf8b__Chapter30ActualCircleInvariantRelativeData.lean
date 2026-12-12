import CannasHarness.Chapter30ActualCircleCylinderInvariantForms
import CannasHarness.Chapter30ActualCircleCouplingUniformPencil
import CannasHarness.Chapter30ActualFlatCircleRelativePrimitive
import CannasHarness.Chapter30ActualNativeRelativePrimitiveCovariance

/-! The actual original moment tube already has the original pulled
form, the literal model form, and the intrinsic radial primitive.
Their action invariances on the whole cylinder are proved and
assembled with the exact exterior equation and genuine common
nondegeneracy strip. No invariant primitive is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ : ℝ} {G E Z M F : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) invariantRelativeProd : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

theorem actual_native_circle_affine_pencil_invariant
    (φ : SmoothAction ℝ G F Z) (g : G) (A B : Form (F×ℝ) N 2)
    (hA : Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) A=A)
    (hB : Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) B=B) (s : ℝ) :
    Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g)
      (actualNativeCouplingAffine A B s)=actualNativeCouplingAffine A B s := by
  let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH a p
  change ((1-s)*A (a p) (fun j => D (v j))+s*B (a p) (fun j => D (v j)))=
    (1-s)*A p v+s*B p v
  exact congrArg₂ (fun a b : ℝ => (1-s)*a+s*b)
    (congrArg (fun C : Form (F×ℝ) N 2 => C p v) hA)
    (congrArg (fun C : Form (F×ℝ) N 2 => C p v) hB)

variable [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F]
local instance invariantRelativeManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

theorem actual_native_flat_circle_relative_primitive_invariant
    (φ : SmoothAction ℝ G F Z) (g : G) (η : Form (F×ℝ) N 2) (hη : η.IsSmooth)
    (hInv : Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) η=η) :
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    let P := actualNativeFlatCircleRelativePrimitive η
    Form.pullback a P=P := by
  dsimp only
  exact actual_native_global_homotopy_primitive_covariant actualNativeFlatCircleRadial
    actual_native_flat_circle_radial_smooth η hη
    ((actualNativeCircleCylinderAction (δ:=δ) φ).action g)
    (actual_native_cylinder_action_element_smooth φ g)
    (actual_native_flat_circle_radial_equivariant φ g) hInv

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [CompleteSpace F] [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)

/-- On the actual tube, the primitive P is constructed explicitly,
is smooth, is zero as a whole ambient fibre at the genuine zero
level, annihilates the original generator, and is invariant. Its
exterior is Γ−σ. The actual pencil is invariant at every real time
and nondegenerate on a common buffered moment strip. -/
theorem actual_original_circle_invariant_relative_data
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (hMoment : ∀ z t, μ (f (z,t))=(t:ℝ))
    (t₀ : nativeMomentInterval δ) (h0 : t₀.val=0)
    (hZero : ∀ z, f (z,t₀)=i.inclusion z)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let σ := actualNativeCouplingForm (δ:=δ) β α
    let P := actualNativeFlatCircleRelativePrimitive (Γ-σ)
    (P.IsSmooth ∧ Form.exteriorDerivative P=Γ-σ ∧ (∀ z, P (z,t₀)=0) ∧
      (∀ (p : N), Form.eval₁ P p (φ.fundamental (1:ℝ) p.1,0)=0)) ∧
    (∀ g : G, Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) P=P ∧
        ∀ s : ℝ, Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g)
          (actualNativeCouplingAffine Γ σ s)=actualNativeCouplingAffine Γ σ s) ∧
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : N, |(p.2:ℝ)|<ε →
      actualNativeLeftNondegenerate (show (F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ from actualNativeCouplingAffine Γ σ s p) := by
  dsimp only
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let σ := actualNativeCouplingForm (δ:=δ) β α
  let η : Form (F×ℝ) N 2 := Γ-σ
  have hη := actual_original_tube_coupling_difference ψ φ w μ hμ i hLevel hI hFree hHam
    f hf hEq hMoment t₀ h0 hZero α hα hNorm hαInv
  have hP := actual_native_flat_circle_relative_primitive_exact η hη.1 hη.2.1 t₀ h0 hη.2.2.2
  refine ⟨⟨hP.1,hP.2.1,hP.2.2,?_⟩,?_,?_⟩
  · exact actual_native_flat_circle_relative_primitive_horizontal η hη.1
      (φ.fundamental (1:ℝ)) hη.2.2.1
  · intro g
    have h := actual_native_original_coupling_forms_invariant ψ φ w hψ i hI f hf hEq α hα hαInv g
    have hinv := actual_native_original_coupling_difference_invariant ψ φ w hψ i hI f hf hEq α hα hαInv g
    exact ⟨actual_native_flat_circle_relative_primitive_invariant φ g η hη.1 hinv,
      actual_native_circle_affine_pencil_invariant φ g Γ σ h.1 h.2⟩
  · exact actual_original_circle_coupling_uniform_nondegenerate_pencil ψ φ w μ hμ i hLevel
      hI hFree hHam f hf hMoment t₀ h0 hZero α hα hNorm

#print axioms actual_native_circle_affine_pencil_invariant
#print axioms actual_native_flat_circle_relative_primitive_invariant
#print axioms actual_original_circle_invariant_relative_data
end CannasHarness.Smooth.Ch30ActualCircleCoupling

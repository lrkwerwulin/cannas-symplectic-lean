import CannasHarness.CodexAIGCChapter17NativeSphereDeRhamTwo

/-! Actual real-cylinder homotopy in all positive degrees and the
degree-two primitive on the literal real cylinder over S³. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set Metric Module IsManifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17Sphere
open Ch26InvariantExtension Ch30CartanPrincipal Ch30NativeMoser Ch06Homotopy

section Cylinder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,E × ℝ)
local notation "IC" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E × ℝ))

local instance cylinderProductChart : ChartedSpace (E × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (M × ℝ))

local instance cylinderProductSelfManifold : IsManifold IP ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) M ℝ

/-- The same actual cylinder contraction as the degree-one calculation,
now with its general positive-degree integral homotopy. -/
theorem cylinder_homotopy {k : ℕ} (A : Form (E × ℝ) (M × ℝ) (k+1))
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form (E × ℝ) (M × ℝ) k, B.IsSmooth ∧
      B.exteriorDerivative = A - Form.pullback (E := E × ℝ) (fun p : M × ℝ ↦ (p.1,0)) A := by
  let H : ℝ × (M × ℝ) → M × ℝ := fun z ↦ (z.2.1,z.1*z.2.2)
  have hH : ContMDiff IC IP ∞ H := by
    rw [modelWithCornersSelf_prod (E := E) (F := ℝ)]
    exact (contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_fst.mul
      (contMDiff_snd.comp contMDiff_snd))
  have h1 : (fun p ↦ H (1,p)) = (id : M × ℝ → M × ℝ) := by
    funext p
    simp [H]
  have h0 : (fun p ↦ H (0,p)) = fun p ↦ (p.1,0) := by
    funext p
    simp [H]
  have he := manifoldCylinderPrimitive_endpoint H hH A hA hc 0 1
  rw [h1,h0,tubularPullback_id] at he
  exact ⟨_,manifoldCylinderPrimitive_smooth H hH A hA 0 1,he⟩

/-- Genuine transfer of global positive-degree native exactness from
the base manifold to its product with the real line. -/
theorem cylinder_closed_has_primitive {k : ℕ}
    (hBase : ∀ (A : Form E M (k+1)), A.IsSmooth → A.IsClosed →
      ∃ B : Form E M k, B.IsSmooth ∧ B.exteriorDerivative = A)
    (A : Form (E × ℝ) (M × ℝ) (k+1)) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form (E × ℝ) (M × ℝ) k, B.IsSmooth ∧ B.exteriorDerivative = A := by
  let j : M → M × ℝ := fun p ↦ (p,0)
  let r : M × ℝ → M := Prod.fst
  have hj : ContMDiff IE IP ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hr : ContMDiff IP IE ∞ r := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  let AW := Form.pullback (E := E) j A
  obtain ⟨B₀,hB₀,hd₀⟩ := hBase AW (nativePullback_isSmooth A hA hj)
    (nativeCollarForm_pullback_isClosed A hA hc j hj)
  obtain ⟨B₁,hB₁,hd₁⟩ := cylinder_homotopy A hA hc
  let B₂ := Form.pullback (E := E × ℝ) r B₀
  have hB₂ : B₂.IsSmooth := nativePullback_isSmooth B₀ hB₀ hr
  have hd₂ : B₂.exteriorDerivative = Form.pullback (E := E × ℝ) (j ∘ r) A := by
    change (Form.pullback (E := E × ℝ) r B₀).exteriorDerivative = _
    rw [nativeExteriorDerivative_pullback B₀ hB₀ hr,hd₀,
      show AW = Form.pullback j A from rfl,← tubularPullback_comp j r hj hr]
  refine ⟨B₁ + B₂,?_,?_⟩
  · intro p
    rw [nativeInChart_add]
    exact (hB₁ p).add (hB₂ p)
  · rw [nativeExteriorDerivative_add _ _ hB₁ hB₂,hd₂,hd₁]
    exact sub_add_cancel _ _

theorem sphereThreeCylinder_closed_two_has_primitive
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [Fact (finrank ℝ G = 3+1)] (a : S G)
    (A : Form (V 3 × ℝ) (S G × ℝ) 2) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form (V 3 × ℝ) (S G × ℝ) 1, B.IsSmooth ∧ B.exteriorDerivative = A :=
  cylinder_closed_has_primitive (sphereThree_closed_two_has_primitive a) A hA hc

end Cylinder

end CannasHarness.Smooth.Ch17Sphere

import Mathlib.Geometry.Manifold.Algebra.Structures
import CannasHarness.CodexAIGCChapter17NativeSphereRadialOverlap
import CannasHarness.CodexAIGCChapter17NativeSphereDeRhamOne
import CannasHarness.CodexAIGCChapter30NativeAmbientCollarSymplecticForm

/-! The actual cylinder homotopy, then exactness of smooth closed
one-forms on the native punctured three-dimensional Euclidean model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Metric Module IsManifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17Sphere
open Ch26InvariantExtension Ch30CartanPrincipal Ch30NativeMoser

section Scalar

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem scalar_d_pullback {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    {g : N → ℝ} (hg : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ g) :
    Form.pullback (E := E) f (scalarDifferentialForm (E := F) g) =
      scalarDifferentialForm (E := E) (g ∘ f) := by
  have h0 : Form.pullback (E := E) f (functionZeroForm (E := F) g) =
      functionZeroForm (E := E) (g ∘ f) := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [← exteriorDerivative_functionZeroForm g hg,
    ← nativeExteriorDerivative_pullback _ ((functionZeroForm_isSmooth_iff g).mpr hg) hf,
    h0,exteriorDerivative_functionZeroForm (g ∘ f) (hg.comp hf)]

end Scalar

section Cylinder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,E × ℝ)
local notation "IC" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E × ℝ))

local instance productChart : ChartedSpace (E × ℝ) (M × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (M × ℝ))

local instance productSelfManifold : IsManifold IP ∞ (M × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) M ℝ

/-- Actual cylinder contraction on the real time factor. -/
theorem cylinderOne_homotopy (A : Form (E × ℝ) (M × ℝ) 1)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form (E × ℝ) (M × ℝ) 0, B.IsSmooth ∧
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
  rw [h1,h0,Ch06Homotopy.tubularPullback_id] at he
  exact ⟨_,manifoldCylinderPrimitive_smooth H hH A hA 0 1,he⟩

theorem cylinderOne_exact (hBase : ∀ (A : Form E M 1), A.IsSmooth → A.IsClosed →
    ∃ f : M → ℝ, ContMDiff IE IR ∞ f ∧ scalarDifferentialForm (E := E) f = A)
    (A : Form (E × ℝ) (M × ℝ) 1) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ f : M × ℝ → ℝ, ContMDiff IP IR ∞ f ∧ scalarDifferentialForm (E := E × ℝ) f = A := by
  let j : M → M × ℝ := fun p ↦ (p,0)
  let r : M × ℝ → M := Prod.fst
  have hj : ContMDiff IE IP ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hr : ContMDiff IP IE ∞ r := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  let W := Form.pullback (E := E) j A
  obtain ⟨f,hf,hd⟩ := hBase W (nativePullback_isSmooth A hA hj)
    (nativeCollarForm_pullback_isClosed A hA hc j hj)
  have hh : Form.pullback (E := E × ℝ) (j ∘ r) A =
      scalarDifferentialForm (E := E × ℝ) (f ∘ r) := by
    rw [Ch06Homotopy.tubularPullback_comp j r hj hr,← show W = Form.pullback j A from rfl,
      ← hd,scalar_d_pullback hr hf]
  obtain ⟨B,hB,he⟩ := cylinderOne_homotopy A hA hc
  change B.exteriorDerivative = A - Form.pullback (E := E × ℝ) (j ∘ r) A at he
  rw [hh] at he
  let g := f ∘ r
  have hg := hf.comp hr
  have hgB : (functionZeroForm (E := E × ℝ) g).IsSmooth :=
    (functionZeroForm_isSmooth_iff g).mpr hg
  let T : Form (E × ℝ) (M × ℝ) 0 := B + functionZeroForm g
  have hT : T.IsSmooth := by
    intro p
    rw [show T = B + functionZeroForm g from rfl,nativeInChart_add]
    exact (hB p).add (hgB p)
  let F := zeroFormFunction T
  have hFT : functionZeroForm (E := E × ℝ) F = T := functionZeroForm_zeroFormFunction T
  have hF := (functionZeroForm_isSmooth_iff F).mp (hFT.symm ▸ hT)
  refine ⟨F,hF,?_⟩
  rw [← exteriorDerivative_functionZeroForm F hF,hFT,
    show T = B + functionZeroForm g from rfl,nativeExteriorDerivative_add _ _ hB hgB,
    exteriorDerivative_functionZeroForm g hg,he]
  exact sub_add_cancel A (scalarDifferentialForm g)

/-- The punctured genuine overlap model inherits exactness from S². -/
theorem puncturedRealThree_closed_one_exact
    (A : Form (V 3) (puncture (V 3)) 1) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ f : puncture (V 3) → ℝ, ContMDiff 𝓘(ℝ,V 3) 𝓘(ℝ,ℝ) ∞ f ∧
      scalarDifferentialForm (E := V 3) f = A := by
  letI : Fact (finrank ℝ (V 3) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := puncturedLogRadiusDiffeo (E := V 3) (n := 2)
  have he : ContMDiff 𝓘(ℝ,V 3) 𝓘(ℝ,V 2 × ℝ) ∞ e := by
    rw [modelWithCornersSelf_prod]
    exact e.contMDiff_toFun
  have hi : ContMDiff 𝓘(ℝ,V 2 × ℝ) 𝓘(ℝ,V 3) ∞ e.symm := by
    rw [modelWithCornersSelf_prod]
    exact e.contMDiff_invFun
  let W := Form.pullback (E := V 2 × ℝ) e.symm A
  obtain ⟨f,hf,hd⟩ := cylinderOne_exact
    (fun B hB hC ↦ sphere_closed_one_has_smooth_primitive (n := 2) (by decide) (standardPole 2) B hB hC)
    W (nativePullback_isSmooth A hA hi) (nativeCollarForm_pullback_isClosed A hA hc e.symm hi)
  refine ⟨f ∘ e,hf.comp he,?_⟩
  rw [← scalar_d_pullback he hf,hd,
    show W = Form.pullback e.symm A from rfl,← Ch06Homotopy.tubularPullback_comp e.symm e hi he,
    show (e.symm : S (V 3) × ℝ → puncture (V 3)) ∘ e = id from funext e.left_inv,
    Ch06Homotopy.tubularPullback_id]

end Cylinder

end CannasHarness.Smooth.Ch17Sphere

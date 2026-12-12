import CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
import CannasHarness.Chapter28ActualNativeLocalFormTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeComparisonOpenTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualNativeLocalFormTransport

variable {D E F X M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "IX" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- An actual native diffeomorphism detects every covariant form, by
the actual inverse of its complete tangent map. -/
theorem actualNativeFullDiffeomorph_pullback_injective {k : ℕ}
    (f : Diffeomorph IX IM X M ∞) :
    Injective (Form.pullback (E:=D) (F:=E) (f:X→M) : Form E M k→Form D X k) := by
  intro a b he
  funext y
  obtain ⟨x,rfl⟩ := f.surjective y
  apply ContinuousAlternatingMap.ext
  intro v
  let L := f.mfderivToContinuousLinearEquiv (by simp) x
  have h := congrArg (fun w : D [⋀^Fin k]→L[ℝ]ℝ↦w (fun i↦L.symm (v i))) (congrFun he x)
  change a (f x) (fun i↦L (L.symm (v i)))=b (f x) (fun i↦L (L.symm (v i))) at h
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

/-- Equality of the full actual pullbacks in a common parameterization
gives the literal ambient comparison form on the original open. -/
theorem actualNativeComparison_form_from_parameter {k : ℕ}
    (U : Opens M) (f : Diffeomorph IX IM X U ∞) (g : U→N)
    (hg : ContMDiff IM IN ∞ g) (a : Form E M k) (b : Form F N k)
    (h : Form.pullback (E:=D) (F:=F) (g∘f) b=
      Form.pullback (E:=D) (F:=E) ((Subtype.val:U→M)∘f) a) :
    Form.pullback (E:=E) (F:=F) g b=Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) a := by
  apply actualNativeFullDiffeomorph_pullback_injective f
  funext x
  have hf : MDifferentiableAt IX IM f x := f.contMDiff.mdifferentiableAt (by simp)
  have hj : MDifferentiableAt IM IM (Subtype.val:U→M) (f x) :=
    (contMDiff_subtype_val (n:=∞)).mdifferentiableAt (by simp)
  rw [←actualNativeForm_pullback_comp_at f g b x hf (hg.mdifferentiableAt (by simp)),
    ←actualNativeForm_pullback_comp_at f (Subtype.val:U→M) a x hf hj]
  exact congrFun h x

/-- The actual corrected comparison as a single native partial
diffeomorphism on the two original ambient manifolds. -/
def actualNativeRelativeComposite (e₀ : PartialDiffeomorph IX IM X M ∞)
    (e₁ : PartialDiffeomorph IX IN X N ∞)
    (C : PartialDiffeomorph IX IX X X ∞) : PartialDiffeomorph IM IN M N ∞ :=
  e₀.symm.trans (C.trans e₁)

theorem actualNativeRelativeComposite_source_of (e₀ : PartialDiffeomorph IX IM X M ∞)
    (e₁ : PartialDiffeomorph IX IN X N ∞) (C : PartialDiffeomorph IX IX X X ∞)
    (x : X) (h₀ : x∈e₀.source) (hC : x∈C.source) (h₁ : C x∈e₁.source) :
    e₀ x∈(actualNativeRelativeComposite e₀ e₁ C).source := by
  refine ⟨e₀.map_source h₀,?_⟩
  change e₀.symm (e₀ x)∈(C.trans e₁).source
  exact (congrArg (fun y : X↦y∈(C.trans e₁).source) (e₀.left_inv h₀)).mpr ⟨hC,h₁⟩

theorem actualNativeRelativeComposite_value (e₀ : PartialDiffeomorph IX IM X M ∞)
    (e₁ : PartialDiffeomorph IX IN X N ∞) (C : PartialDiffeomorph IX IX X X ∞)
    (x : X) (h₀ : x∈e₀.source) :
    actualNativeRelativeComposite e₀ e₁ C (e₀ x)=e₁ (C x) :=
  congrArg (fun y : X↦e₁ (C y)) (e₀.left_inv h₀)

variable (e₀ : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,E) X M ∞)
  (e₁ : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,F) X N ∞) (C : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) X X ∞)
  (W : Opens X) (h₀ : (W:Set X)⊆e₀.source) (hC : (W:Set X)⊆C.source)
  (h₁ : MapsTo C (W:Set X) e₁.source)

include hC h₁ in
theorem actualNativeRelativeOpenImage_le :
    (actualPartialDiffeomorphOpenImage e₀ W h₀:Set M)⊆(actualNativeRelativeComposite e₀ e₁ C).source := by
  rintro _ ⟨x,hx,rfl⟩
  exact actualNativeRelativeComposite_source_of e₀ e₁ C x (h₀ hx) (hC hx) (h₁ hx)

/-- Actual open-to-open realization, including inverse, with no
proposed additional form or inverse. -/
def actualNativeRelativeOpenComparison :
    Diffeomorph IM IN (actualPartialDiffeomorphOpenImage e₀ W h₀)
      (actualPartialDiffeomorphOpenImage (actualNativeRelativeComposite e₀ e₁ C) _
        (actualNativeRelativeOpenImage_le e₀ e₁ C W h₀ hC h₁)) ∞ :=
  actualPartialDiffeomorphRestrictOpen _ _ _

theorem actualNativeRelativeOpenComparison_value (x : W) :
    (actualNativeRelativeOpenComparison e₀ e₁ C W h₀ hC h₁ (actualPartialDiffeomorphRestrictOpen e₀ W h₀ x):N)=
      e₁ (C x.val) :=
  actualNativeRelativeComposite_value e₀ e₁ C x (h₀ x.property)

/-- The complete Moser endpoint transport yields a genuine equality
of two ambient form pullbacks on the actual open domain. -/
theorem actualNativeRelativeOpenComparison_form {k : ℕ}
    (a : Form E M k) (b : Form F N k)
    (hForm : ∀ x∈(W:Set X),Form.pullback (E:=D) (F:=F) ((e₁:X→N)∘C) b x=
      Form.pullback (E:=D) (F:=E) (e₀:X→M) a x) :
    let U := actualPartialDiffeomorphOpenImage e₀ W h₀
    let G := actualNativeRelativeOpenComparison e₀ e₁ C W h₀ hC h₁
    Form.pullback (E:=E) (F:=F) (fun x:U↦(G x:N)) b=
      Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) a := by
  let U := actualPartialDiffeomorphOpenImage e₀ W h₀
  let G := actualNativeRelativeOpenComparison e₀ e₁ C W h₀ hC h₁
  let f : Diffeomorph IX IM W U ∞ := actualPartialDiffeomorphRestrictOpen e₀ W h₀
  let g : U→N := fun x↦(G x:N)
  let j : W→X := Subtype.val
  have hG : ContMDiff IM IN ∞ g := contMDiff_subtype_val.comp G.contMDiff
  refine actualNativeComparison_form_from_parameter U f g hG a b ?_
  have hEq : g∘f=((e₁:X→N)∘C)∘j := funext
    (actualNativeRelativeOpenComparison_value e₀ e₁ C W h₀ hC h₁)
  funext x
  rw [hEq]
  change Form.pullback (E:=D) (F:=F) (((e₁:X→N)∘C)∘j) b x=
    Form.pullback (E:=D) (F:=E) ((e₀:X→M)∘j) a x
  have hj : MDifferentiableAt IX IX j x := (contMDiff_subtype_val (n:=∞)).mdifferentiableAt (by simp)
  have hh := (e₁.mdifferentiableAt (by simp) (h₁ x.property)).comp _
    (C.mdifferentiableAt (by simp) (hC x.property))
  rw [actualNativeForm_pullback_comp_at j ((e₁:X→N)∘C) b x hj hh,
    actualNativeForm_pullback_comp_at j (e₀:X→M) a x hj (e₀.mdifferentiableAt (by simp) (h₀ x.property)),
    actualNativeForm_openSubtype_pullback, actualNativeForm_openSubtype_pullback]
  exact hForm x x.property

end CannasHarness.Chapter28ActualNativeComparisonOpenTransport

import CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
import CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence
import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter30ActualOriginalCircleCouplingEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence
open CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
open CannasHarness.Chapter28ActualMarkedOriginalMoserFlow

variable {D Y L E F M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iʸ" => 𝓘(ℝ,Y)
local notation "Iᴾ" => Iᴸ.prod Iʸ
local notation "Iᶠ" => 𝓘(ℝ,D×Y)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
variable (A : Opens Y)
local notation "X" => (L×A)
local instance markedNativeChart : ChartedSpace (D×Y) X := prodChartedSpace D L Y A
local instance markedNativeSmooth : IsManifold Iᶠ ∞ X := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=Iᴸ) (I':=Iʸ) (n:=∞) L A

/-- Flatten only the product-model dictionary; the actual native
source, open target, forward map and inverse stay the same. -/
def actualMarkedChartFlattenSource (U : Opens M) (e : Diffeomorph Iᴾ Iᴹ X U ∞) :
    Diffeomorph Iᶠ Iᴹ X U ∞ :=
  ⟨e.toEquiv,(by rw [modelWithCornersSelf_prod]; exact e.contMDiff),
    (by rw [modelWithCornersSelf_prod]; exact e.symm.contMDiff)⟩

/-- The actual full ambient symplectic tensor pulls back to the
same original marked product as a genuine smooth closed
nondegenerate form. No extra tensor or inverse hypothesis. -/
def actualMarkedOpenChartSymplecticForm (U : Opens M)
    (e : Diffeomorph Iᴾ Iᴹ X U ∞) (w : SymplecticForm E M) : SymplecticForm (D×Y) X :=
  ⟨Form.pullback (E:=D×Y) (F:=E) (fun x : X↦(e x:M)) w.form,
    actual_native_open_diffeomorphism_pullback_symplectic w U (actualMarkedChartFlattenSource A U e)⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ L] [Group L] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualMarkedOpenChartEmbedding_contMDiff (U : Opens M) (e : Diffeomorph Iᴾ Iᴹ X U ∞) :
    ContMDiff Iᶠ Iᴹ ∞ (fun x : X↦(e x:M)) :=
  contMDiff_subtype_val.comp (actualMarkedChartFlattenSource A U e).contMDiff

/-- Invariance of the ORIGINAL full tensor transports to the true
restricted marked chart under exact equivariance, not a model law. -/
theorem actualMarkedOpenChartSymplecticForm_invariant (U : Opens M)
    (e : Diffeomorph Iᴾ Iᴹ X U ∞) (w : SymplecticForm E M)
    (a : X→X) (ha : ContMDiff Iᶠ Iᶠ ∞ a) (b : M→M) (hb : ContMDiff Iᴹ Iᴹ ∞ b)
    (hEq : ∀ x : X,(e (a x):M)=b (e x))
    (hω : Form.pullback (E:=E) (F:=E) b w.form=w.form) :
    Form.pullback (E:=D×Y) (F:=D×Y) a (actualMarkedOpenChartSymplecticForm A U e w).form=
      (actualMarkedOpenChartSymplecticForm A U e w).form := by
  let f : X→M := fun x↦(e x:M)
  have hf := actualMarkedOpenChartEmbedding_contMDiff A U e
  have he : f∘a=b∘f := funext hEq
  funext x
  change Form.pullback (E:=D×Y) (F:=D×Y) a (Form.pullback (E:=D×Y) (F:=E) f w.form) x=
    Form.pullback (E:=D×Y) (F:=E) f w.form x
  rw [←actualNativeForm_pullback_comp_at a f w.form x
      (ha.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    he,actualNativeForm_pullback_comp_at f b w.form x
      (hf.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)),hω]

variable {H : Type} [CompactSpace L] [T2Space L]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

/-- Construct the actual marked Moser correction BETWEEN genuine
ambient-chart pullbacks on the same product. The output compares the
two original ambient charts off the zero orbit. Only the whole
zero-orbit equality must be checked in the specific model; the
flow, inverse, invariance of the pulled tensors, and endpoint
transport are not extra data. -/
theorem exists_actualTwoChartMarkedRelativeComparison
    (R : H→*(Y≃L[ℝ]Y)) (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap))
    (hInv : ∀ g : H,MapsTo (R g) A A) (hConv : Convex ℝ (A:Set Y))
    (z : A) (hz : z.val=0)
    (U : Opens M) (V : Opens N) (e₀ : Diffeomorph Iᴾ Iᴹ X U ∞)
    (e₁ : Diffeomorph Iᴾ Iᴺ X V ∞) (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (a₀ : L→H→M→M) (a₁ : L→H→N→N)
    (hS₀ : ∀ l g,ContMDiff Iᴹ Iᴹ ∞ (a₀ l g)) (hS₁ : ∀ l g,ContMDiff Iᴺ Iᴺ ∞ (a₁ l g))
    (hP₀ : ∀ l g,Form.pullback (E:=E) (F:=E) (a₀ l g) ω₀.form=ω₀.form)
    (hP₁ : ∀ l g,Form.pullback (E:=F) (F:=F) (a₁ l g) ω₁.form=ω₁.form)
    (hE₀ : ∀ l g (x : X),
      (e₀ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g x):M)=a₀ l g (e₀ x))
    (hE₁ : ∀ l g (x : X),
      (e₁ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g x):N)=a₁ l g (e₁ x))
    (hMatch : ∀ l : L,(actualMarkedOpenChartSymplecticForm A V e₁ ω₁).form (l,z)=
      (actualMarkedOpenChartSymplecticForm A U e₀ ω₀).form (l,z)) :
    ∃ C : PartialDiffeomorph Iᶠ Iᶠ X X ∞,
      (∀ l : L,(l,z)∈C.source ∧ C (l,z)=(l,z)) ∧
      (∀ (l : L)(g : H),
        let a := actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g
        MapsTo a C.source C.source ∧ MapsTo a C.target C.target ∧
        EqOn (C ∘ a) (a ∘ C) C.source) ∧
      ∀ x∈C.source,
        Form.pullback (E:=D×Y) (F:=F) (fun y : X↦(e₁ (C y):N)) ω₁.form x=
          Form.pullback (E:=D×Y) (F:=E) (fun y : X↦(e₀ y:M)) ω₀.form x := by
  let ψ₀ := actualMarkedOpenChartSymplecticForm A U e₀ ω₀
  let ψ₁ := actualMarkedOpenChartSymplecticForm A V e₁ ω₁
  have hI₀ (l : L)(g : H) :
      Form.pullback (E:=D×Y) (F:=D×Y) (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g) ψ₀.form=ψ₀.form :=
    actualMarkedOpenChartSymplecticForm_invariant A U e₀ ω₀
      (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g) (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g).contMDiff
      (a₀ l g) (hS₀ l g) (hE₀ l g) (hP₀ l g)
  have hI₁ (l : L)(g : H) :
      Form.pullback (E:=D×Y) (F:=D×Y) (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g) ψ₁.form=ψ₁.form :=
    actualMarkedOpenChartSymplecticForm_invariant A V e₁ ω₁
      (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g) (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l g).contMDiff
      (a₁ l g) (hS₁ l g) (hE₁ l g) (hP₁ l g)
  obtain ⟨C,hC0,hCI,hCΩ⟩ := exists_actualMarkedRelativeSymplecticEquivalence A R hR hInv hConv z hz
    ψ₀ ψ₁ hMatch hI₀ hI₁
  refine ⟨C,hC0,hCI,?_⟩
  intro x hx
  let f₁ : X→N := fun y↦(e₁ y:N)
  have hf₁ := actualMarkedOpenChartEmbedding_contMDiff A V e₁
  change Form.pullback (E:=D×Y) (F:=F) (f₁∘C) ω₁.form x=ψ₀.form x
  rw [actualNativeForm_pullback_comp_at C f₁ ω₁.form x
    (C.mdifferentiableAt (by simp) hx) (hf₁.mdifferentiableAt (by simp))]
  exact hCΩ x hx

end CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison

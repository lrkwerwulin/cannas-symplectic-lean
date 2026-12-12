import CannasHarness.Chapter28ActualBookMarkedMoserAnchor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualNativeComparisonWholeCenter
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter

variable {X M N V E F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace V X]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
/-- The true native local comparison on the common chart domain. -/
def actualNativeComparedCharts
    (a:PartialDiffeomorph Iₓ I₀ X M ∞) (b:PartialDiffeomorph Iₓ I₁ X N ∞) :
    PartialDiffeomorph I₀ I₁ M N ∞ :=
  PartialDiffeomorph.trans (PartialDiffeomorph.symm a) b


theorem actualNativeComparedCharts_source
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X N ∞) (x:M) :
    x∈(actualNativeComparedCharts e₀ e₁).source ↔ x∈e₀.target ∧ e₀.symm x∈e₁.source := by
  change x∈(e₀.symm.toOpenPartialHomeomorph.trans e₁.toOpenPartialHomeomorph).source ↔ _
  rw [OpenPartialHomeomorph.trans_source]
  rfl

theorem actualNativeComparedCharts_on_common
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X N ∞) (x:X) (hx₀:x∈e₀.source) (hx₁:x∈e₁.source) :
    e₀ x∈(actualNativeComparedCharts e₀ e₁).source ∧ actualNativeComparedCharts e₀ e₁ (e₀ x)=e₁ x := by
  have hi : e₀.symm (e₀ x)=x := e₀.left_inv hx₀
  refine ⟨(actualNativeComparedCharts_source e₀ e₁ _).mpr ⟨e₀.map_source hx₀,hi.symm ▸ hx₁⟩,?_⟩
  change e₁ (e₀.symm (e₀ x))=e₁ x
  rw [hi]

/-- Actual domain stability and native comparison equivariance
under a single source transformation preserving the two chart domains. -/
theorem actualNativeComparedCharts_equivariant
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X N ∞) (s:X→X) (a₀:M→M) (a₁:N→N)
    (hS₀:∀x∈e₀.source,s x∈e₀.source) (hS₁:∀x∈e₁.source,s x∈e₁.source)
    (hE₀:∀x∈e₀.source,e₀ (s x)=a₀ (e₀ x)) (hE₁:∀x∈e₁.source,e₁ (s x)=a₁ (e₁ x)) :
    ∀p∈(actualNativeComparedCharts e₀ e₁).source,
      a₀ p∈(actualNativeComparedCharts e₀ e₁).source ∧
      actualNativeComparedCharts e₀ e₁ (a₀ p)=a₁ (actualNativeComparedCharts e₀ e₁ p) := by
  intro p hp
  obtain ⟨hT,hS⟩ := (actualNativeComparedCharts_source e₀ e₁ p).mp hp
  let x := e₀.symm p
  have hx : x∈e₀.source := e₀.map_target hT
  have he : e₀ x=p := e₀.right_inv hT
  have he' : actualNativeComparedCharts e₀ e₁ p=e₁ x := rfl
  obtain ⟨hm,hf⟩ := actualNativeComparedCharts_on_common e₀ e₁ (s x) (hS₀ x hx) (hS₁ x hS)
  rw [hE₀ x hx,he] at hm
  rw [hE₀ x hx,he,hE₁ x hS,←he'] at hf
  exact ⟨hm,hf⟩

theorem actualNativeComparedCharts_common_moment
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X N ∞) {Y:Type} (m₀:M→Y) (m₁:N→Y)
    (hM:∀x∈e₀.source∩e₁.source,m₀ (e₀ x)=m₁ (e₁ x)) :
    ∀p∈(actualNativeComparedCharts e₀ e₁).source,m₁ (actualNativeComparedCharts e₀ e₁ p)=m₀ p := by
  intro p hp
  obtain ⟨hT,hS⟩ := (actualNativeComparedCharts_source e₀ e₁ p).mp hp
  have h := (hM (e₀.symm p) ⟨e₀.map_target hT,hS⟩).symm
  have he : e₀ (e₀.symm p)=p := e₀.right_inv hT
  change m₁ (actualNativeComparedCharts e₀ e₁ p)=m₀ (e₀ (e₀.symm p)) at h
  rwa [he] at h

/-- Agreement of the full chart tensors yields equality of the
actual pulled-back original forms at the original image point,
on all original ambient tangent arguments. Uses the genuine
native local inverse rather than merely tangential restriction. -/
theorem actualNativeComparedCharts_pullback_eq_at
    (e₀ : PartialDiffeomorph Iₓ I₀ X M ∞) (e₁ : PartialDiffeomorph Iₓ I₁ X N ∞)
    (η₀:Form E M 2) (η₁:Form F N 2) (x:X)
    (hx₀:x∈e₀.source) (hx₁:x∈e₁.source)
    (hPair:∀u v:V,actualChartTensor e₁ η₁ x u v=actualChartTensor e₀ η₀ x u v) :
    Form.pullback (E:=E) (F:=F) (actualNativeComparedCharts e₀ e₁:M→N) η₁ (e₀ x)=η₀ (e₀ x) := by
  let C := actualNativeComparedCharts e₀ e₁
  let p := e₀ x
  let A : V→L[ℝ]E := mfderiv Iₓ I₀ (e₀:X→M) x
  let B : E→L[ℝ]V := mfderiv I₀ Iₓ (e₀.symm:M→X) p
  let D : V→L[ℝ]F := mfderiv Iₓ I₁ (e₁:X→N) x
  let J : E→L[ℝ]F := mfderiv I₀ I₁ (C:M→N) p
  have hi : e₀.symm p=x := e₀.left_inv hx₀
  have hT : p∈e₀.target := e₀.map_source hx₀
  have hdB := e₀.symm.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hT
  have hdA := e₀.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hx₀
  have hdD := e₁.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hx₁
  have hJ : J=D.comp B := by
    have hh := mfderiv_comp_of_eq hdD hdB hi
    let f : X→(E→L[ℝ]F) := fun z↦(mfderiv Iₓ I₁ (e₁:X→N) z:V→L[ℝ]F).comp B
    have h : f (e₀.symm p)=f x := congrArg f hi
    exact hh.trans h
  have hG : ((e₀:X→M) ∘ (e₀.symm:M→X))=ᶠ[𝓝 p] id := by
    filter_upwards [e₀.open_target.mem_nhds hT] with z hz
    exact e₀.right_inv hz
  have hBA : A.comp B=ContinuousLinearMap.id ℝ E := by
    have ha : (mfderiv I₀ I₀ ((e₀:X→M) ∘ (e₀.symm:M→X)) p:E→L[ℝ]E)=A.comp B := by
      let f : X→(E→L[ℝ]E) := fun z↦(mfderiv Iₓ I₀ (e₀:X→M) z:V→L[ℝ]E).comp B
      have h : f (e₀.symm p)=f x := congrArg f hi
      exact (mfderiv_comp_of_eq hdA hdB hi).trans h
    have hg := Filter.EventuallyEq.mfderiv_eq (I:=I₀) (I':=I₀) hG
    rw [mfderiv_id] at hg
    exact ha.symm.trans hg
  have hVal : C p=e₁ x := (actualNativeComparedCharts_on_common e₀ e₁ x hx₀ hx₁).2
  have hv (u v:E) : η₁ (C p) ![J u,J v]=η₀ p ![u,v] := by
    have h := hPair (B u) (B v)
    change η₁ (e₁ x) ![D (B u),D (B v)]=η₀ p ![A (B u),A (B v)] at h
    have hBJ (a:E) : J a=D (B a) := congrArg (fun f:E→L[ℝ]F↦f a) hJ
    have hAB (a:E) : A (B a)=a := congrArg (fun f:E→L[ℝ]E↦f a) hBA
    exact (congrArg (fun t:N×(F×F)↦η₁ t.1 ![t.2.1,t.2.2])
      (congrArg₂ Prod.mk hVal (congrArg₂ Prod.mk (hBJ u) (hBJ v)))).trans
        (h.trans (congrArg (fun t:E×E↦η₀ p ![t.1,t.2]) (congrArg₂ Prod.mk (hAB u) (hAB v))))
  apply ContinuousAlternatingMap.ext
  intro z
  change η₁ (C p) (J ∘ z)=η₀ p z
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> rfl
  have hJz : J ∘ z=![J (z 0),J (z 1)] := by funext i; fin_cases i <;> rfl
  exact (congrArg (η₁ (C p)) hJz).trans ((hv (z 0) (z 1)).trans (congrArg (η₀ p) hz).symm)

end CannasHarness.Chapter28ActualNativeComparisonWholeCenter

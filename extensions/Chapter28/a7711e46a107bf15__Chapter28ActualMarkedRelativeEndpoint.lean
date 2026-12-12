import CannasHarness.Chapter28ActualMarkedAmbientSource
import CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
import CannasHarness.Chapter28ActualNativeComparisonOpenTransport
import CannasHarness.Chapter28ActualCompactInvariantComparisonWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedRelativeEndpoint
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedAmbientSource
open CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
open CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
open CannasHarness.Chapter28ActualNativeComparisonOpenTransport
open CannasHarness.Chapter28ActualCompactInvariantComparisonWindow

variable {D Y L E M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IP" => (𝓘(ℝ,D).prod 𝓘(ℝ,Y))
local notation "IF" => 𝓘(ℝ,D×Y)
local notation "IM" => 𝓘(ℝ,E)
local instance endpointProductCharts (A : Opens Y) : ChartedSpace (D×Y) (L×A) :=
  prodChartedSpace D L Y A

/-- The actual chart on the common inherited product, with full
source, unchanged original open image, and actual inverse. -/
def actualFullMarkedProductChart (A : Opens Y) (x0 : L×A)
    (e : PartialDiffeomorph IP IM (L×Y) M ∞)
    (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source) :
    PartialDiffeomorph IF IM (L×A) M ∞ :=
  let U := actualPartialDiffeomorphOpenImage e _ hA
  let T := actualNativeOpenTopDiffeomorph (L×A) IF
  actualOpenDiffeomorphAmbient ⊤ U
    (T.trans (actualMarkedChartFlattenSource A U (actualMarkedProductTubeDiffeomorph e A hA)))
    ⟨x0,mem_univ _⟩

theorem actualFullMarkedProductChart_source (A : Opens Y) (x0 : L×A)
    (e : PartialDiffeomorph IP IM (L×Y) M ∞)
    (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source) (x : L×A) :
    x∈(actualFullMarkedProductChart A x0 e hA).source := mem_univ _

theorem actualFullMarkedProductChart_value (A : Opens Y) (x0 : L×A)
    (e : PartialDiffeomorph IP IM (L×Y) M ∞)
    (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source) (x : L×A) :
    actualFullMarkedProductChart A x0 e hA x=e (x.1,x.2.val) := by
  let U := actualPartialDiffeomorphOpenImage e _ hA
  let T := actualNativeOpenTopDiffeomorph (L×A) IF
  exact actualOpenDiffeomorphAmbient_apply (⊤:Opens (L×A)) U
    (T.trans (actualMarkedChartFlattenSource A U (actualMarkedProductTubeDiffeomorph e A hA)))
    ⟨x0,mem_univ _⟩ (T.symm x)

variable {F N H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [Group L] [LieGroup 𝓘(ℝ,D) ∞ L] [CompactSpace L] [PreconnectedSpace L]
  [Group H] [TopologicalSpace H] [CompactSpace H]
local notation "IN" => 𝓘(ℝ,F)

/-- Actual native endpoint symplectic comparison between the two
ORIGINAL ambient open submanifolds. Its source genuinely shrinks
to a preconnected invariant open containing the entire zero orbit,
without assuming that the original flow domain is connected. -/
theorem exists_actualMarkedRelativeEndpoint
    (A : Opens Y) (z : A) (hz : z.val=0)
    (R : H→*(Y≃L[ℝ]Y)) (hR : Continuous (fun h : H↦(R h).toContinuousLinearMap))
    (hInv : ∀ h:H,MapsTo (R h) A A)
    (e₀ : PartialDiffeomorph IP IM (L×Y) M ∞)
    (e₁ : PartialDiffeomorph IP IN (L×Y) N ∞)
    (hA₀ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₀.source)
    (hA₁ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e₁.source)
    (a₀ : L→H→M→M) (a₁ : L→H→N→N)
    (hE₀ : ∀ (l : L)(h : H)(x : L×Y),x∈e₀.source→e₀ (l*x.1,R h x.2)=a₀ l h (e₀ x))
    (hE₁ : ∀ (l : L)(h : H)(x : L×Y),x∈e₁.source→e₁ (l*x.1,R h x.2)=a₁ l h (e₁ x))
    (Ω₀ : SymplecticForm E M) (Ω₁ : SymplecticForm F N)
    (C : PartialDiffeomorph IF IF (L×A) (L×A) ∞)
    (hZ : ∀ l:L,(l,z)∈C.source ∧ C (l,z)=(l,z))
    (hCI : ∀ (l : L)(h : H),
      let a := actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h
      EqOn (C ∘ a) (a ∘ C) C.source)
    (hForm : ∀ x∈C.source,
      Form.pullback (E:=D×Y) (F:=F) (fun y : L×A↦e₁ ((C y).1,(C y).2.val)) Ω₁.form x=
        Form.pullback (E:=D×Y) (F:=E) (fun y : L×A↦e₀ (y.1,y.2.val)) Ω₀.form x) :
    ∃ (U : Opens M) (V : Opens N) (e : Diffeomorph IM IN U V ∞),
      IsPreconnected (U:Set M) ∧
      (∃ p : U,p.val=e₀ (1,(0:Y)) ∧ (e p).val=e₁ (1,(0:Y))) ∧
      (∀ l:L,e₀ (l,(0:Y))∈U ∧ e₁ (l,(0:Y))∈V) ∧
      (∀ (l:L)(h:H)(x:U),a₀ l h x.val∈U) ∧
      (∀ (l:L)(h:H)(x:U)(hx:a₀ l h x.val∈U),
        (e ⟨a₀ l h x.val,hx⟩:N)=a₁ l h (e x)) ∧
      Form.pullback (E:=E) (F:=F) (fun x:U↦(e x:N)) Ω₁.form=
        Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) Ω₀.form := by
  let M₀ := actualFullMarkedProductChart A ((1:L),z) e₀ hA₀
  let M₁ := actualFullMarkedProductChart A ((1:L),z) e₁ hA₁
  obtain ⟨B,hB,hB0,hConv,hBI,hSource⟩ :=
    exists_actualCompactInvariantComparisonWindow R hR A z hz C.source C.open_source (fun l↦(hZ l).1)
  let W : Opens (L×A) := ⟨{x | x.2.val∈B},B.isOpen.preimage (continuous_subtype_val.comp continuous_snd)⟩
  have hW : (W:Set (L×A))⊆C.source := fun x hx↦hSource x hx
  let s₀ : (W:Set (L×A))⊆M₀.source := fun x _↦actualFullMarkedProductChart_source A ((1:L),z) e₀ hA₀ x
  let s₁ : MapsTo C (W:Set (L×A)) M₁.source := fun x _↦actualFullMarkedProductChart_source A ((1:L),z) e₁ hA₁ (C x)
  let U := actualPartialDiffeomorphOpenImage M₀ W s₀
  let V := actualPartialDiffeomorphOpenImage (actualNativeRelativeComposite M₀ M₁ C) _
    (actualNativeRelativeOpenImage_le M₀ M₁ C W s₀ hW s₁)
  let e := actualNativeRelativeOpenComparison M₀ M₁ C W s₀ hW s₁
  let u : W→U := actualPartialDiffeomorphRestrictOpen M₀ W s₀
  have h0 : ∀ l:L,(l,z)∈W := by
    intro l
    change z.val∈B
    rw [hz]
    exact hB0
  have he (x : W) : (e (u x)).val=M₁ (C x.val) :=
    actualNativeRelativeOpenComparison_value M₀ M₁ C W s₀ hW s₁ x
  have hq (l : L) : (u ⟨(l,z),h0 l⟩).val=e₀ (l,(0:Y)) := by
    change M₀ (l,z)=e₀ (l,(0:Y))
    exact (actualFullMarkedProductChart_value A ((1:L),z) e₀ hA₀ (l,z)).trans
      (congrArg (fun y:Y↦e₀ (l,y)) hz)
  have ht (l : L) : (e (u ⟨(l,z),h0 l⟩)).val=e₁ (l,(0:Y)) := by
    rw [he]
    change M₁ (C (l,z))=e₁ (l,(0:Y))
    rw [(hZ l).2]
    exact (actualFullMarkedProductChart_value A ((1:L),z) e₁ hA₁ (l,z)).trans
      (congrArg (fun y:Y↦e₁ (l,y)) hz)
  have hS (l : L)(h : H)(x : W) :
      actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h x.val∈W :=
    hBI h x.property
  have hE0 (l : L)(h : H)(x : L×A) :
      M₀ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h x)=a₀ l h (M₀ x) := by
    rw [actualFullMarkedProductChart_value,actualFullMarkedProductChart_value]
    exact hE₀ l h (x.1,x.2.val) (hA₀ ⟨mem_univ _,x.2.property⟩)
  have hE1 (l : L)(h : H)(x : L×A) :
      M₁ (actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h x)=a₁ l h (M₁ x) := by
    rw [actualFullMarkedProductChart_value,actualFullMarkedProductChart_value]
    exact hE₁ l h (x.1,x.2.val) (hA₁ ⟨mem_univ _,x.2.property⟩)
  refine ⟨U,V,e,?_,⟨u ⟨(1,z),h0 1⟩,hq 1,ht 1⟩,?_,?_,?_,?_⟩
  · exact (actualMarkedOpenProduct_preconnected (L:=L) A B hB hConv).image M₀
      (M₀.contMDiffOn.continuousOn.mono s₀)
  · intro l
    exact ⟨hq l ▸ (u ⟨(l,z),h0 l⟩).property,ht l ▸ (e (u ⟨(l,z),h0 l⟩)).property⟩
  · intro l h x
    obtain ⟨w,rfl⟩ := (actualPartialDiffeomorphRestrictOpen M₀ W s₀).surjective x
    let w' : W := ⟨actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h w.val,hS l h w⟩
    exact hE0 l h w.val ▸ (u w').property
  · intro l h x hx
    obtain ⟨w,rfl⟩ := (actualPartialDiffeomorphRestrictOpen M₀ W s₀).surjective x
    let w' : W := ⟨actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h w.val,hS l h w⟩
    have hww : u w'=⟨a₀ l h (u w).val,hx⟩ := Subtype.ext (hE0 l h w.val)
    have hc := hCI l h (hW w.property)
    change C w'.val=actualMarkedRhoDiffeomorph (D:=D) A R hInv z l h (C w.val) at hc
    change (e ⟨a₀ l h (u w).val,hx⟩:N)=a₁ l h (e (u w))
    exact (congrArg (fun t:U↦(e t:N)) hww.symm).trans
      ((he w').trans ((congrArg (fun T:L×A↦M₁ T) hc).trans
        ((hE1 l h (C w.val)).trans (congrArg (a₁ l h) (he w).symm))))
  · apply actualNativeRelativeOpenComparison_form M₀ M₁ C W s₀ hW s₁ Ω₀.form Ω₁.form
    have he0 : (M₀:L×A→M)=(fun y↦e₀ (y.1,y.2.val)) := funext
      (actualFullMarkedProductChart_value A ((1:L),z) e₀ hA₀)
    have he1 : (M₁:L×A→N)∘C=(fun y↦e₁ ((C y).1,(C y).2.val)) := funext
      (fun y↦actualFullMarkedProductChart_value A ((1:L),z) e₁ hA₁ (C y))
    rw [he0,he1]
    exact fun x hx↦hForm x (hW hx)

end CannasHarness.Chapter28ActualMarkedRelativeEndpoint

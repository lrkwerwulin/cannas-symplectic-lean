import CannasHarness.Chapter30ActualTorusSplitMomentChart
import CannasHarness.Chapter30ActualTorusProductLebesgueCoordinates

/-! Actual native inverse chart into the original open ambient
moment tube, as a real composition of physical chart, standard
Euclidean reindexing and the true original band diffeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
  {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {c : ℝ}
local notation "EF" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => EF×Y
local notation "V" => EuclideanSpace ℝ J
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IF" => 𝓘(ℝ,EF)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB

variable [ChartedSpace (EuclideanSpace ℝ K) Z] [ChartedSpace (EuclideanSpace ℝ J) M]

def actualBookAmbientTorusInverseChart (e : J≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (z₀ : Z) (t₀ : VB) : OpenPartialHomeomorph V M :=
  let L := bookActualTorusProductEuclideanCoordinates e
  (((L.symm.toHomeomorph.toOpenPartialHomeomorph).trans (actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀)).trans
    d.toHomeomorph.toOpenPartialHomeomorph).trans (U.openPartialHomeomorphSubtypeCoe ⟨d (z₀,t₀)⟩)

theorem actual_book_ambient_torus_inverse_chart_apply (e : J≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (z₀ : Z) (t₀ : VB) (x : V) :
    actualBookAmbientTorusInverseChart e U d z₀ t₀ x=
      (d (actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀
        ((bookActualTorusProductEuclideanCoordinates e).symm x)):M) := rfl

theorem actual_book_ambient_torus_inverse_chart_source (e : J≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (z₀ : Z) (t₀ : VB) :
    (actualBookAmbientTorusInverseChart e U d z₀ t₀).source=
      (bookActualTorusProductEuclideanCoordinates e).symm ⁻¹'
        ((chartAt EF z₀).target×ˢ(VB:Set Y)) := by
  let L := bookActualTorusProductEuclideanCoordinates e
  let E₀ := actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀
  let E₁ := d.toHomeomorph.toOpenPartialHomeomorph
  let E₂ := U.openPartialHomeomorphSubtypeCoe ⟨d (z₀,t₀)⟩
  let E₃ := L.symm.toHomeomorph.toOpenPartialHomeomorph
  change (((E₃.trans E₀).trans E₁).trans E₂).source=_
  have hs₃ : E₃.source=univ := rfl
  have hs₁ : E₁.source=univ := rfl
  have hs₂ : E₂.source=univ := Opens.openPartialHomeomorphSubtypeCoe_source U _
  rw [OpenPartialHomeomorph.trans_source,hs₂,preimage_univ,inter_univ,
    OpenPartialHomeomorph.trans_source,hs₁,preimage_univ,inter_univ,
    OpenPartialHomeomorph.trans_source,hs₃,univ_inter,actual_book_native_split_chart_source]
  rfl

variable [IsManifold 𝓘(ℝ,EuclideanSpace ℝ K) ∞ Z]

theorem actual_book_ambient_torus_inverse_chart_smooth (e : J≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (z₀ : Z) (t₀ : VB) :
    ContMDiffOn IV IV ∞ (actualBookAmbientTorusInverseChart e U d z₀ t₀)
      (actualBookAmbientTorusInverseChart e U d z₀ t₀).source := by
  let L := bookActualTorusProductEuclideanCoordinates e
  let E₀ := actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀
  let f : N→M := fun p => (d p:M)
  have hL : ContMDiff IV IH ∞ L.symm := (L.symm : V→L[ℝ]H).contDiff.contMDiff
  have he : ContMDiffOn IH IH ∞ E₀ E₀.source := actual_book_native_split_moment_chart_smooth VB z₀ t₀
  have hf : ContMDiff IH IV ∞ f := contMDiff_subtype_val.comp d.contMDiff
  let W := (actualBookAmbientTorusInverseChart e U d z₀ t₀).source
  have hMap : MapsTo L.symm W E₀.source := by
    rw [show W=(actualBookAmbientTorusInverseChart e U d z₀ t₀).source from rfl,
      actual_book_ambient_torus_inverse_chart_source,show E₀.source=_ from
        actual_book_native_split_chart_source VB z₀ t₀]
    exact mapsTo_preimage _ _
  have h : ContMDiffOn IV IV ∞ (f ∘ (E₀ ∘ L.symm)) W :=
    hf.comp_contMDiffOn (he.comp hL.contMDiffOn hMap)
  exact h

omit [IsManifold 𝓘(ℝ,EF) ∞ Z] in
theorem actual_book_ambient_torus_inverse_chart_moment (e : J≃K⊕I) (U : Opens M)
    (d : Diffeomorph IH IV N U ∞) (z₀ : Z) (t₀ : VB)
    (μ : M→Y) (a : Y) (hμ : ∀ p : N, μ (d p:M)=a+(p.2:Y))
    (x : V) (hx : x∈(actualBookAmbientTorusInverseChart e U d z₀ t₀).source) :
    μ (actualBookAmbientTorusInverseChart e U d z₀ t₀ x)=
      a+((bookActualTorusProductEuclideanCoordinates e).symm x).2 := by
  let y := (bookActualTorusProductEuclideanCoordinates e).symm x
  have hy : y∈(actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀).source := by
    rw [actual_book_native_split_chart_source]
    rwa [actual_book_ambient_torus_inverse_chart_source] at hx
  rw [actual_book_ambient_torus_inverse_chart_apply,hμ]
  exact congrArg (a+·) (actual_book_native_split_moment_chart_value VB z₀ t₀ y hy).2

#print axioms actual_book_ambient_torus_inverse_chart_source
#print axioms actual_book_ambient_torus_inverse_chart_smooth
#print axioms actual_book_ambient_torus_inverse_chart_moment
end CannasHarness.Smooth.Ch30BookCircle

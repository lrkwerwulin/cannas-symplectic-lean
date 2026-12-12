import CannasHarness.Chapter28ActualStockOverlapPairAction
import CannasHarness.Chapter28ActualStockFreeMomentCalibration

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter28ActualStockOverlapPairAction

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Dᶜ" => CircleProductModel I
local notation "Iᶜ" => 𝓘(ℝ,Dᶜ)
local notation "Iᴾ" => (Iᴸ.prod Iᶜ)
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance activeAtlas : ChartedSpace Dᶜ C := standardCircleProductChartedSpace I
local instance angleLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J
local instance pairAtlas : ChartedSpace (D×Dᶜ) P := prodChartedSpace D L Dᶜ C
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

def actualStockGaugeOpen (δ:T) : TopologicalSpace.Opens X := ⟨δ.source,δ.open_source⟩

/-- This is the literal ratio of the two actual angular values of
the same transition. It is globally defined on the pairwise source
and makes no choice of a logarithm. -/
def actualStockGaugeFreeRatio (δ:T) (x:actualStockGaugeOpen δ) : L :=
  (δ x.1).1 / x.1.1

theorem actualStockGaugeFreeRatio_smooth (δ:T) :
    ContMDiff Iₓ Iᴸ ∞ (actualStockGaugeFreeRatio δ) := by
  let U := actualStockGaugeOpen δ
  have hF : ContMDiff Iₓ Iᴸ ∞ (@Prod.fst L (F×W)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hX : ContMDiff Iₓ Iₓ ∞ (Subtype.val:U→X) := contMDiff_subtype_val
  have hδ : ContMDiff Iₓ Iₓ ∞ (fun x:U↦δ x.1) :=
    δ.contMDiffOn_toFun.comp_contMDiff hX (fun x↦x.property)
  exact (hF.comp hδ).div (hF.comp hX)

/-- Use the exact standard Circle, not just a complex number
equivalent to one. The proof applies at every collapsed coordinate. -/
def actualStockGaugeActiveCircle (δ:T) (p:X→Complex) (hp:∀x∈δ.source,‖p x‖=1)
    (x:actualStockGaugeOpen δ) : Circle :=
  ⟨p x.1,mem_sphere_zero_iff_norm.mpr (hp x.1 x.property)⟩

theorem actualStockGaugeActiveCircle_smooth (δ:T) (p:X→Complex)
    (hP:ContMDiffOn Iₓ 𝓘(ℝ,Complex) ∞ p δ.source) (hp:∀x∈δ.source,‖p x‖=1) :
    ContMDiff Iₓ (𝓡 1) ∞ (actualStockGaugeActiveCircle δ p hp) := by
  let U := actualStockGaugeOpen δ
  letI := finrank_real_complex_fact'
  haveI : IsManifold Iₓ ∞ X := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I:=Iᴸ) (I':=𝓘(ℝ,F×W)) (n:=∞) L (F×W)
  have hV : ContMDiff Iₓ Iₓ ∞ (Subtype.val:U→X) := contMDiff_subtype_val
  have hd : ContMDiff Iₓ 𝓘(ℝ,Complex) ∞ (p∘(Subtype.val:U→X)) :=
    hP.comp_contMDiff hV (fun x↦x.property)
  exact hd.codRestrict_sphere (fun x↦mem_sphere_zero_iff_norm.mpr (hp x.1 x.property))

/-- Native smoothness, actual phase readout, and invariance under
both independent factors. The domain is the genuine open stock
chart transition. No claim is made that its raw free coordinate is
unchanged. -/
structure ActualStockPairGauge (δ:T) (g:actualStockGaugeOpen δ→P) : Prop where
  smooth : ContMDiff Iₓ Iᴾ ∞ g
  angle : ∀x,(g x).1*x.1.1=(δ x.1).1
  slice : ∀x i,((g x).2 i:Complex)*x.1.2.2 i=(δ x.1).2.2 i
  invariant : ∀(a:P) (x:actualStockGaugeOpen δ) (h:actualStockOverlapPairAction a x.1∈δ.source),
    g ⟨actualStockOverlapPairAction a x.1,h⟩=g x

variable [DecidableEq I]

/-- Assemble the actual joint gauge into the native product of the
same free and active circles. The rotation laws at individual sites
are consequences of the full actual product action. The resulting
gauge is genuinely smooth up to and on the whole collapsed locus. -/
theorem exists_actualStockPairGauge
    (δ:T) (hEq:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source ∧
      δ (actualStockOverlapPairAction a x)=actualStockOverlapPairAction a (δ x))
    (hRad:∀i:I,∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖) :
    ∃g:actualStockGaugeOpen δ→P,ActualStockPairGauge δ g := by
  classical
  have hPhase (i:I) : ∃p,ActualStockAxisPhaseOn δ i δ.source p := by
    apply exists_actualStockAxisPhase_onEntireSource δ i _ (hRad i)
    intro x hx a
    simpa only [actualStockOverlapPairAction_single] using hEq (1,actualStockSinglePhase i a) x hx
  choose p hp using hPhase
  let U := actualStockGaugeOpen δ
  have hUnit (i:I) (x:X) (hx:x∈δ.source) : ‖p i x‖=1 := ((hp i).2 x hx).1
  let c : U→C := fun x i↦actualStockGaugeActiveCircle δ (p i) (hUnit i) x
  let g : U→P := fun x↦(actualStockGaugeFreeRatio δ x,c x)
  have hc : ContMDiff Iₓ Iᶜ ∞ c :=
    standardCircleProduct_contMDiff_of_coords I Iₓ c (fun i↦
      actualStockGaugeActiveCircle_smooth δ (p i) (hp i).1 (hUnit i))
  refine ⟨g,⟨(actualStockGaugeFreeRatio_smooth δ).prodMk hc,?_,?_,?_⟩⟩
  · intro x
    change (δ x.1).1/x.1.1*x.1.1=(δ x.1).1
    simp [div_eq_mul_inv,mul_assoc]
  · intro x i
    change p i x.1*x.1.2.2 i=(δ x.1).2.2 i
    exact (mul_comm _ _).trans (((hp i).2 x.1 x.property).2.symm)
  · intro a x hx
    refine Prod.ext ?_ (funext ?_)
    · have he := congrArg (@Prod.fst L (F×W)) (hEq a x.1 x.property).2
      change (δ (actualStockOverlapPairAction a x.1)).1/(a.1*x.1.1)=(δ x.1).1/x.1.1
      rw [he]
      change (a.1*(δ x.1).1)/(a.1*x.1.1)=(δ x.1).1/x.1.1
      exact (Group.isUnit a.1).mul_div_mul_left _ _
    · intro i
      apply Circle.ext
      exact actualStockAxisPhase_pairInvariant δ i (p i) (hp i) a (hEq a) x.property

#print axioms actualStockGaugeFreeRatio_smooth
#print axioms actualStockGaugeActiveCircle_smooth
#print axioms exists_actualStockPairGauge
end CannasHarness.Chapter28ActualStockPairGauge

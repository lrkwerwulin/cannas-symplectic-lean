import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAffineConeLift
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts

variable {N I J K S Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "G" => (N→Circle)
local notation "V" => Y×S
local notation "X" => L×V
local notation "Bᵣ" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (CircleProductModel J×V) X := prodChartedSpace (CircleProductModel J) L V V

local notation "vₐ" => (fun (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I)↦actualStockPeriodExponentialJet (R (Sum.inl i)))
local notation "v𝒻" => (fun (R:Basis (I⊕J) ℝ (N→ℝ)) (j:J)↦actualStockPeriodExponentialJet (R (Sum.inr j)))

/-- Actual continuous choice of the positive-real representatives
of the collapsed complex axes, with genuine carrier transport. -/
def actualStockAffineConeRadius (R:Basis (I⊕J) ℝ (N→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K) (γ:ℝ)
    (u:Bᵣ) : S :=
  Ψ.symm (fun k↦(Real.sqrt (-u (vₐ R (κ.symm k))/γ):ℂ))

/-- The actual section also removes the genuine nonlinear free
tail. It preserves a nonzero original transverse carrier and
does not force the free quadratic terms to vanish. -/
def actualStockAffineConeLift (R:Basis (I⊕J) ℝ (N→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (Φ:Y≃L[ℝ](J→ℝ)) (tail:S→Bᵣ) (γ:ℝ) (u:Bᵣ) : V :=
  let w := actualStockAffineConeRadius R Ψ κ γ u
  (Φ.symm (fun j↦u (v𝒻 R j)-tail w (v𝒻 R j)),w)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem actualStockAffineConeRadius_continuous (R:Basis (I⊕J) ℝ (N→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K) (γ:ℝ) :
    Continuous (actualStockAffineConeRadius R Ψ κ γ) := by
  apply Ψ.symm.continuous.comp
  apply continuous_pi
  intro k
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (((ContinuousLinearMap.apply ℝ ℝ (vₐ R (κ.symm k))).continuous.neg).div_const γ))

omit [Fintype I] [Fintype J] [Fintype K] in
theorem actualStockAffineConeLift_continuous (R:Basis (I⊕J) ℝ (N→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (Φ:Y≃L[ℝ](J→ℝ)) (tail:S→Bᵣ) (γ:ℝ) (hTail:Continuous tail) :
    Continuous (actualStockAffineConeLift R Ψ κ Φ tail γ) := by
  let w := actualStockAffineConeRadius R Ψ κ γ
  have hw : Continuous w := actualStockAffineConeRadius_continuous R Ψ κ γ
  have hF : Continuous (fun u:Bᵣ↦fun j:J↦u (v𝒻 R j)-tail (w u) (v𝒻 R j)) := by
    apply continuous_pi
    intro j
    let P := ContinuousLinearMap.apply ℝ ℝ (v𝒻 R j)
    exact P.continuous.sub (P.continuous.comp (hTail.comp hw))
  exact (Φ.symm.continuous.comp hF).prodMk hw

omit [Fintype I] [Fintype J] [Fintype K] in
theorem actualStockAffineConeLift_zero (R:Basis (I⊕J) ℝ (N→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (Φ:Y≃L[ℝ](J→ℝ)) (tail:S→Bᵣ) (γ:ℝ) (h0:tail 0=0) :
    actualStockAffineConeLift R Ψ κ Φ tail γ 0=0 := by
  have hw : actualStockAffineConeRadius R Ψ κ γ 0=0 := by
    have h : (fun k : K↦(Real.sqrt (-((0:Bᵣ) (vₐ R (κ.symm k)))/γ):ℂ))=0 := by
      funext k
      simp
    unfold actualStockAffineConeRadius
    rw [h,map_zero]
  unfold actualStockAffineConeLift
  dsimp only
  rw [hw,h0]
  simp
  rfl

omit [Fintype I] [Fintype K] in
/-- The original full native covector along the actual representative
has exactly the stated value; no new independent curve or moment
map is postulated. -/
theorem actualStockAffineConeLift_value
    (ψ:SmoothAction D G E M) (μ:M→Bᵣ) (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S))
    (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ) (hγ:0<γ)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (u:Bᵣ) (hu:∀i:I,u (vₐ R i)≤0)
    (hs:(1,actualStockAffineConeLift R Ψ κ C.coframe C.tail γ u)∈C.nativeChart.source) :
    μ (C.nativeChart (1,actualStockAffineConeLift R Ψ κ C.coframe C.tail γ u))=
      μ (C.nativeChart (1,0,0))+u := by
  let w := actualStockAffineConeRadius R Ψ κ γ u
  let y := C.coframe.symm (fun j↦u (v𝒻 R j)-C.tail w (v𝒻 R j))
  let p := C.nativeChart (1,0,0)
  have E₀ := C.affine (1,actualStockAffineConeLift R Ψ κ C.coframe C.tail γ u) hs
  change μ (C.nativeChart (1,y,w))=μ p+C.lin y+C.tail w at E₀
  change μ (C.nativeChart (1,y,w))=μ p+u
  rw [E₀]
  have h : (μ p+C.lin y+C.tail w).toLinearMap=(μ p+u).toLinearMap := (actualBookMarkedNativeBasis R).ext
    (fun k↦by
      change μ p (actualBookMarkedNativeBasis R k)+C.lin y (actualBookMarkedNativeBasis R k)+
          C.tail w (actualBookMarkedNativeBasis R k)=μ p (actualBookMarkedNativeBasis R k)+u (actualBookMarkedNativeBasis R k)
      cases k with
      | inl i =>
        rw [actualBookMarkedNativeBasis_apply,C.linear_active,C.tail_active,add_zero]
        have hw : Ψ w (κ i)=(Real.sqrt (-u (vₐ R i)/γ):ℂ) := by
          change Ψ (Ψ.symm (fun k↦(Real.sqrt (-u (vₐ R (κ.symm k))/γ):ℂ))) (κ i)=_
          rw [Ψ.apply_symm_apply,κ.symm_apply_apply]
        rw [hw,Complex.normSq_ofReal,Real.mul_self_sqrt (div_nonneg (neg_nonneg.mpr (hu i)) hγ.le)]
        field_simp [hγ.ne']
      | inr j =>
        rw [actualBookMarkedNativeBasis_apply,C.linear_free]
        change μ p (v𝒻 R j)+C.coframe (C.coframe.symm (fun k↦u (v𝒻 R k)-C.tail w (v𝒻 R k))) j+
          C.tail w (v𝒻 R j)=_
        rw [C.coframe.apply_symm_apply]
        ring)
  exact ContinuousLinearMap.ext (fun x↦LinearMap.congr_fun h x)

#print axioms actualStockAffineConeLift_continuous
#print axioms actualStockAffineConeLift_value
end CannasHarness.Chapter28ActualStockAffineConeLift

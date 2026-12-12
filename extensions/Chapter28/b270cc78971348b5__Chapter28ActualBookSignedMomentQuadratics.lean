import CannasHarness.Chapter28ActualBookMarkedMomentCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualBookSignedMomentQuadratics
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe

variable {I K S : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The actual signed quadratic in a literal complex weight
coordinate as a real continuous bilinear form. -/
def actualBookSignedWeightBilinear (Ψ:S≃L[ℝ](K→ℂ)) (k:K) (γ:ℝ) :
    S→L[ℝ]S→L[ℝ]ℝ :=
  let C : S→L[ℝ]ℂ := (ContinuousLinearMap.proj k).comp Ψ.toContinuousLinearMap
  let A := Complex.reCLM.comp C
  let B := Complex.imCLM.comp C
  (-γ) • (A.smulRight A+B.smulRight B)

theorem actualBookSignedWeightBilinear_diag (Ψ:S≃L[ℝ](K→ℂ)) (k:K) (γ:ℝ) (w:S) :
    actualBookSignedWeightBilinear Ψ k γ w w=-(γ*Complex.normSq (Ψ w k)) := by
  change -γ*((Ψ w k).re*(Ψ w k).re+(Ψ w k).im*(Ψ w k).im)=_
  rw [Complex.normSq_apply]
  ring

variable [Fintype I]

/-- The entire same-signed simultaneous slice quadratic in the
actual marked complex coefficients, not an assumed bilinear
presentation of the moment readout. -/
def actualBookSignedAllWeightBilinear (Ψ:S≃L[ℝ](K→ℂ)) (κ:I→K) (γ:ℝ) :
    S→L[ℝ]S→L[ℝ]ℝ :=
  ∑i:I,actualBookSignedWeightBilinear Ψ (κ i) γ

theorem actualBookSignedAllWeightBilinear_diag (Ψ:S≃L[ℝ](K→ℂ)) (κ:I→K) (γ:ℝ) (w:S) :
    actualBookSignedAllWeightBilinear Ψ κ γ w w=∑i:I,-(γ*Complex.normSq (Ψ w (κ i))) := by
  rw [actualBookSignedAllWeightBilinear,sum_apply,sum_apply]
  exact Finset.sum_congr rfl (fun i _↦actualBookSignedWeightBilinear_diag Ψ (κ i) γ w)

variable {N J : Type} [Fintype N] [Fintype J]
local notation "Dɢ" => CircleProductModel N

omit [Fintype J] in
/-- The actual simultaneous normalized direction is the sum of
the literal native calibrated active basis vectors. The real
period-one `2π` factor is carried by the native exponential jet. -/
theorem actualBookMarkedDiagonalPeriod_native_basis
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) :
    actualStockPeriodExponentialJet
      (actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i)))=
    ∑i:I,actualBookMarkedNativeBasis R (Sum.inl i) := by
  have he : actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i))=∑i:I,R (Sum.inl i) := by
    funext n
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _↦congrFun (hR (Sum.inl i)) n)
  rw [he,map_sum]
  exact Finset.sum_congr rfl (fun i _↦(actualBookMarkedNativeBasis_apply R (Sum.inl i)).symm)

omit [Fintype J] in
/-- The exact quadratic on the literal simultaneous native
period is obtained from each book signed active coordinate and
the actual finite marked basis. -/
theorem actualBookMarkedNativeMomentRead_slice
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (c:Dɢ→L[ℝ]ℝ) (b:J→ℝ) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I→K) (γ:ℝ) (w:S) :
    let ξ := actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i)))
    actualBookMarkedNativeMomentRead R c b (fun i↦-(γ*Complex.normSq (Ψ w (κ i)))) ξ=
      c ξ+actualBookSignedAllWeightBilinear Ψ κ γ w w := by
  let ξ : Dɢ := actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i)))
  let q : I→ℝ := fun i↦-(γ*Complex.normSq (Ψ w (κ i)))
  let d := actualBookMarkedNativeMomentRead R c b q
  let L : Dɢ→L[ℝ]ℝ := d-c
  have he : L ξ=actualBookSignedAllWeightBilinear Ψ κ γ w w := by
    change L (actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i))))=_
    rw [actualBookMarkedDiagonalPeriod_native_basis B R hR,map_sum,actualBookSignedAllWeightBilinear_diag]
    apply Finset.sum_congr rfl
    intro i _
    change actualBookMarkedNativeMomentRead R c b q (actualBookMarkedNativeBasis R (Sum.inl i))-
      c (actualBookMarkedNativeBasis R (Sum.inl i))=q i
    rw [actualBookMarkedNativeMomentRead_apply_basis]
    simp
  change d ξ=c ξ+actualBookSignedAllWeightBilinear Ψ κ γ w w
  change d ξ-c ξ=actualBookSignedAllWeightBilinear Ψ κ γ w w at he
  linarith only [he]

end CannasHarness.Chapter28ActualBookSignedMomentQuadratics

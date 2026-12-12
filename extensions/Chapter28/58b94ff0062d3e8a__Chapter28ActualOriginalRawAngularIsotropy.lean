import CannasHarness.Chapter28ActualOriginalRawCenterOrientations
import CannasHarness.Chapter28ActualRawCenterCoframeLinear
import CannasHarness.Chapter28ActualBookMarkedMomentCoframe
import CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open LinearMap (BilinForm)
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalRawAngularIsotropy
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualOriginalRawCenterOrientations
open CannasHarness.Chapter28ActualRawCenterCoframeLinear

variable {N I J Y E M:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "W" => (I→ℂ)
local notation "F" => (Y×W)
local notation "V" => (D×F)
local notation "Z" => ((D×Y)×W)
local notation "X" => (L×F)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,F)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The exact actual period-one angular basis in the stock free
torus native atlas. -/
def actualRawFreeAngleBasis : Basis J ℝ D :=
  (Pi.basisFun ℝ J).map (actualStockPeriodEquiv J)

theorem actualRawFreeAngleBasis_apply (j:J) :
    actualRawFreeAngleBasis j=actualStockPeriodExponentialJet ((Pi.basisFun ℝ J) j) := by
  rw [actualRawFreeAngleBasis,Basis.map_apply]; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Calibrate the genuine native angular column against the original
Hamiltonian generator directly from the angular orbit equation and
literal primitive period monomial. -/
theorem actualOriginalRawAngularJet_column
    (ψ:SmoothAction Dɢ G E M) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀k:I⊕J,realIntegerLatticePoint (B k)=R k)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (hCenter:((1:L),(0:F))∈e.source)
    (hOrbit:∀l:L,e (l,0)=ψ.action (actualBookStockFreeMonomial B l) (e (1,0))) (j:J) :
    let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,0)
    d (actualRawFreeAngleBasis j,0)=
      ψ.fundamental (actualStockPeriodExponentialJet (R (Sum.inr j))) (e (1,0)) := by
  classical
  let k : L→X := fun l↦(l,0)
  let δ : L→*G := actualBookStockFreeMonomial B
  let p := e ((1:L),(0:F))
  let a : G→M := fun g↦ψ.action g p
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,0)
  let u : D := actualRawFreeAngleBasis j
  have hk : ContMDiff Iᴸ Iₓ ∞ k := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hkD : (mfderiv Iᴸ Iₓ k (1:L):D→L[ℝ]V)=ContinuousLinearMap.inl ℝ D F := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  have heD := e.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hCenter
  have hA : (mfderiv Iᴸ Iₘ ((e:X→M) ∘ k) (1:L):D→L[ℝ]E)=d.comp (ContinuousLinearMap.inl ℝ D F) := by
    rw [mfderiv_comp (1:L) heD (hk.mdifferentiableAt (by simp))]
    rw [hkD]
  have hδ := actualBookStockFreeMonomial_smooth B
  have hsa : ContMDiff Iɢ Iₘ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hB : (mfderiv Iᴸ Iₘ (a ∘ δ) (1:L):D→L[ℝ]E)=
      (mfderiv Iɢ Iₘ a (1:G):Dɢ→L[ℝ]E).comp (mfderiv Iᴸ Iɢ δ (1:L):D→L[ℝ]Dɢ) := by
    have h := mfderiv_comp (1:L) (hsa.mdifferentiableAt (x:=δ 1) (by simp))
      (hδ.mdifferentiableAt (x:=1) (by simp))
    change (mfderiv Iᴸ Iₘ (a ∘ δ) (1:L):D→L[ℝ]E)=
      (mfderiv Iɢ Iₘ a (δ 1):Dɢ→L[ℝ]E).comp (mfderiv Iᴸ Iɢ δ (1:L):D→L[ℝ]Dɢ) at h
    rwa [map_one δ] at h
  have hEq : ((e:X→M) ∘ k)=a ∘ δ := funext hOrbit
  rw [hEq] at hA
  have h := congrArg (fun A:D→L[ℝ]E↦A u) (hA.symm.trans hB)
  have hJ : (mfderiv Iᴸ Iɢ δ (1:L):D→L[ℝ]Dɢ) u=
      actualStockPeriodExponentialJet (R (Sum.inr j)) := by
    change (mfderiv Iᴸ Iɢ (actualBookStockFreeMonomial B) (1:L):D→L[ℝ]Dɢ)
      (actualRawFreeAngleBasis j)=_
    rw [actualRawFreeAngleBasis_apply,actualBookStockFreeMonomial_derivative_basis B R hR,
      actualBookMarkedNativeBasis_apply]
  change d (u,0)=(mfderiv Iɢ Iₘ a (1:G):Dɢ→L[ℝ]E)
    ((mfderiv Iᴸ Iɢ δ (1:L):D→L[ℝ]Dɢ) u) at h
  rw [hJ] at h
  exact h

/-- The actual original raw orbital tangent block is isotropic,
deduced from the signed original Hamiltonian equations and actual
native abelian moment invariance, without an assumed signed chart
tensor or an already normalized moment formula. -/
theorem actualOriginalRawAngularIsotropy
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀k:I⊕J,realIntegerLatticePoint (B k)=R k)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (hCenter:((1:L),(0:F))∈e.source)
    (hOrbit:∀l:L,e (l,0)=ψ.action (actualBookStockFreeMonomial B l) (e (1,0))) :
    let b := actualOriginalRawCenterBilinear e η.form (1,0)
    ∀u v:D,b (actualRawAngleIn u) (actualRawAngleIn v)=0 := by
  let p := e ((1:L),(0:F))
  let β := actualOriginalRawCenterBilinear e η.form (1,0)
  let a : D→ₗ[ℝ]Z := actualRawAngleIn
  let A := actualRawFreeAngleBasis (J:=J)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,0)
  let B₀ : BilinForm ℝ D := β.compl₁₂ a a
  have hFun (u v:Dɢ) : Form.eval₂ η.form p (ψ.fundamental u p) (ψ.fundamental v p)=0 := by
    let g : M→ℝ := fun x↦μ x u
    let q : G→M := fun h↦ψ.action h p
    have hg : ContMDiff Iₘ Iᴿ ∞ g :=
      (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contMDiff.comp hμ.smooth
    have hq : ContMDiff Iɢ Iₘ ∞ q := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have hEq : g ∘ q=(fun _ : G↦g p) := funext (fun h↦
      (hμ.equivariant h p u).trans (congrArg (μ p) (actualAbelianAdjointAtOne_apply h⁻¹ u)))
    have hZero : (mfderiv Iɢ Iᴿ (g ∘ q) (1:G) : Dɢ→L[ℝ]ℝ)=0 := by rw [hEq,mfderiv_const]
    have h := mfderiv_comp (1:G) (hg.mdifferentiableAt (x:=q 1) (by simp))
      (hq.mdifferentiableAt (x:=1) (by simp))
    have hq1 : q 1=p := ψ.one p
    change (mfderiv Iɢ Iᴿ (g ∘ q) (1:G) : Dɢ→L[ℝ]ℝ)=
      (mfderiv Iₘ Iᴿ g (q 1):E→L[ℝ]ℝ).comp (mfderiv Iɢ Iₘ q (1:G):Dɢ→L[ℝ]E) at h
    rw [hq1,hZero] at h
    have hPair := congrArg (fun A:Dɢ→L[ℝ]ℝ↦A v) h.symm
    change (mfderiv Iₘ Iᴿ g p:E→L[ℝ]ℝ) (ψ.fundamental v p)=0 at hPair
    exact (hμ.hamiltonian u p (ψ.fundamental v p)).symm.trans hPair
  have hb : B₀=0 := A.ext (fun j↦A.ext (fun k↦by
    change β (a (A j)) (a (A k))=0
    rw [actualOriginalRawCenterBilinear_eval]
    change Form.eval₂ η.form p (d (A j,0)) (d (A k,0))=0
    rw [actualOriginalRawAngularJet_column ψ B R hR e hCenter hOrbit j,
      actualOriginalRawAngularJet_column ψ B R hR e hCenter hOrbit k]
    exact hFun _ _))
  change ∀u v:D,B₀ u v=0
  intro u v
  rw [hb]
  rfl

#print axioms actualOriginalRawAngularJet_column
#print axioms actualOriginalRawAngularIsotropy
end CannasHarness.Chapter28ActualOriginalRawAngularIsotropy
